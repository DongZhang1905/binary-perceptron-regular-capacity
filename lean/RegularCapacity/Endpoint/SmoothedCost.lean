import RegularCapacity.Endpoint.Flux

/-!
# The integrated cost of the smoothed row

Each energy is integrable and contracts separately. The statements
allow the physical clock speed and the reference variance to vanish.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Endpoint

open Spectral

open MeasureTheory Filter Topology

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {μ : Measure X} {ν : Measure Y} {K : X → Y → ℝ}
variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]
variable {m g k : X → ℝ} {q : ℝ}

theorem Smoothing.compare {f : X → ℝ} {u : Y → ℝ} (hK : Smoothing ν K)
    (hf : Integrable f μ) (hu : AEMeasurable u ν)
    (h : ∀ y, 0 ≤ u y ∧ u y ≤ smooth μ K f y) :
    Integrable u ν ∧ (∫ y, u y ∂ν) ≤ ∫ x, f x ∂μ := by
  have hi := hK.integrable hf
  have hu' : Integrable u ν := by
    apply hi.mono' hu.aestronglyMeasurable
    exact Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs,abs_of_nonneg (h y).1]; exact (h y).2
  exact ⟨hu',(integral_mono hu' hi (fun y => (h y).2)).trans_eq (hK.preserves hf)⟩

def smoothedDrift (μ : Measure X) (K : X → Y → ℝ) (m g : X → ℝ) (y : Y) :=
  smooth μ K (fun x => g x*m x) y/smooth μ K m y

def smoothedVariance (μ : Measure X) (K : X → Y → ℝ) (m k : X → ℝ) (y : Y) :=
  smooth μ K k y/smooth μ K m y

namespace Flux

theorem drift_energy (h : Flux μ q m g k) (hK : Smoothing ν K) :
    let u := fun y => smooth μ K m y*(smoothedDrift μ K m g y)^2
    Integrable u ν ∧ (∫ y, u y ∂ν) ≤ ∫ x, g x^2*m x ∂μ := by
  intro u
  apply hK.compare h.squared
  · have hm := (hK.integrable h.law).aemeasurable
    exact hm.mul (((hK.integrable h.linear).aemeasurable.div hm).pow_const 2)
  · intro y
    have hp := h.positive hK y
    refine ⟨mul_nonneg hp.le (sq_nonneg _),?_⟩
    unfold u smoothedDrift
    exact le_trans (le_of_eq (by field_simp)) (h.drift_point hK y)

theorem variance_energy (h : Flux μ q m g k) (hK : Smoothing ν K) :
    let u := fun y => smooth μ K m y*loss q (smoothedVariance μ K m k y)
    Integrable u ν ∧ (∫ y, u y ∂ν) ≤ ∫ x, loss (q*m x) (k x) ∂μ := by
  intro u
  apply hK.compare h.deficit
  · have hm := (hK.integrable h.law).aemeasurable
    have hv := ((hK.integrable h.noise).aemeasurable.div hm).sqrt
    exact hm.mul ((aemeasurable_const.max (aemeasurable_const.sub hv)).pow_const 2)
  · intro y
    have hp := h.positive hK y
    refine ⟨mul_nonneg hp.le (sq_nonneg _),?_⟩
    unfold u smoothedVariance
    rw [divided_loss hp,mul_comm _ q]
    exact h.variance_point hK y


omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
theorem nonneg (h : Flux μ q m g k) (hK : Smoothing ν K) (y : Y) :
    0 ≤ smoothedVariance μ K m k y :=
  div_nonneg (integral_nonneg fun x => mul_nonneg (hK.positive x y).le (h.variance x))
    (h.positive hK y).le

theorem second_moment (h : Flux μ q m g k) (hK : Smoothing ν K) :
    (∫ y, smooth μ K m y*(√(smoothedVariance μ K m k y))^2 ∂ν) = ∫ x, k x ∂μ := by
  apply Eq.trans _ (hK.preserves h.noise)
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  dsimp only
  rw [Real.sq_sqrt (h.nonneg hK y),smoothedVariance,mul_div_cancel₀ _ (h.positive hK y).ne']

omit [IsFiniteMeasure μ] [MeasurableSpace Y] in
theorem flat (hz : ∀ᵐ x ∂μ, g x*m x = 0) (y : Y) :
    smoothedDrift μ K m g y = 0 := by
  have he : smooth μ K (fun x => g x*m x) y = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hz] with x hx
    simp [hx]
  rw [smoothedDrift,he,zero_div]

def cost (μ : Measure X) (K : X → Y → ℝ) (m g k : X → ℝ) (p P q : ℝ) (y : Y) :=
  smooth μ K m y*((smoothedDrift μ K m g y)^2/P + loss q (smoothedVariance μ K m k y)/p)

theorem cost_le {p P : ℝ} (h : Flux μ q m g k) (hK : Smoothing ν K)
    (hp : 0 ≤ p) (hP : 0 ≤ P) :
    Integrable (cost μ K m g k p P q) ν ∧
    (∫ y, cost μ K m g k p P q y ∂ν) ≤
      (∫ x, g x^2*m x ∂μ)/P + (∫ x, loss (q*m x) (k x) ∂μ)/p := by
  have hd := h.drift_energy hK
  have hv := h.variance_energy hK
  unfold cost
  simp only [mul_add,← mul_div_assoc]
  refine ⟨(hd.1.div_const P).add (hv.1.div_const p),?_⟩
  rw [integral_add (hd.1.div_const P) (hv.1.div_const p),integral_div,integral_div]
  exact add_le_add (div_le_div_of_nonneg_right hd.2 hP) (div_le_div_of_nonneg_right hv.2 hp)

end Flux

end RegularCapacity.Endpoint
end
