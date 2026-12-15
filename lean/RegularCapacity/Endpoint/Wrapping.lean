import RegularCapacity.Endpoint.Affinity
import Mathlib.Probability.IdentDistrib

/-!
# Centered representatives on a circle and the lifted endpoint

The L¹ cost of passing from a representative to a lift is controlled
by a second moment divided by the half-circumference. A one-sided
estimate for the negative part suffices.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Endpoint

open Spectral

open MeasureTheory ProbabilityTheory Filter Topology

def wrap (D x : ℝ) : ℝ := x-2*D*⌊(x+D)/(2*D)⌋

def negative (x : ℝ) : ℝ := max 0 (-x)

theorem wrap_measurable (D : ℝ) : Measurable (wrap D) := by
  have h : Measurable (fun x : ℝ => ⌊x⌋) := Int.floor_mono.measurable
  have hc : Measurable (fun x : ℤ => (x:ℝ)) := Measurable.of_discrete
  exact measurable_id.sub (measurable_const.mul
    (hc.comp (h.comp ((measurable_id.add measurable_const).div measurable_const))))

theorem negative_measurable : Measurable negative := measurable_const.max measurable_id.neg

variable {D x : ℝ}

theorem wrap_range (hD : 0 < D) (x : ℝ) : wrap D x ∈ Set.Ico (-D) D := by
  have hp : 0 < 2*D := by positivity
  have hl := (le_div_iff₀ hp).mp (Int.floor_le ((x+D)/(2*D)))
  have hu := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one ((x+D)/(2*D)))
  unfold wrap
  constructor <;> linarith

theorem wrap_small (hD : 0 < D) (hx : |x| < D) : wrap D x = x := by
  have hp : 0 < 2*D := by positivity
  obtain ⟨ha,hb⟩ := abs_lt.mp hx
  have he : ⌊(x+D)/(2*D)⌋ = 0 := Int.floor_eq_zero_iff.mpr
    ⟨div_nonneg (by linarith) hp.le,(div_lt_one hp).mpr (by linarith)⟩
  simp [wrap,he]

theorem wrap_period (hD : 0 < D) (x : ℝ) (j : ℤ) :
    wrap D (x+2*D*j) = wrap D x := by
  have he : (x+2*D*j+D)/(2*D) = (x+D)/(2*D)+j := by field_simp; ring
  rw [wrap,wrap,he,Int.floor_add_intCast,Int.cast_add]
  ring

theorem wrap_abs (hD : 0 < D) (x : ℝ) : |wrap D x| ≤ |x| := by
  rcases lt_or_ge |x| D with h|h
  · rw [wrap_small hD h]
  exact le_trans (abs_le.mpr ⟨(wrap_range hD x).1,(wrap_range hD x).2.le⟩) h

theorem negative_le (x : ℝ) : negative x ≤ |x| :=
  max_le (abs_nonneg _) (neg_le_abs _)

theorem negative_wrap (hD : 0 < D) (x : ℝ) :
    |negative x-negative (wrap D x)| ≤ x^2/D := by
  rcases lt_or_ge |x| D with h|h
  · rw [wrap_small hD h,sub_self,abs_zero]
    positivity
  have hs : |x| ≤ x^2/D := (le_div_iff₀ hD).mpr (by
    nlinarith [mul_le_mul_of_nonneg_left h (abs_nonneg x),sq_abs x])
  have hx : 0 ≤ negative x := le_max_left _ _
  have hw : 0 ≤ negative (wrap D x) := le_max_left _ _
  exact (abs_sub_le_iff.mpr ⟨(sub_le_self _ hw).trans (negative_le x),
    (sub_le_self _ hx).trans ((negative_le _).trans (wrap_abs hD x))⟩).trans hs

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
variable {μ : Measure Ω} {ν : Measure Ξ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {X Z : Ω → ℝ} {Y : Ξ → ℝ}

omit [IsProbabilityMeasure μ] in
theorem negative_integrable (hX : Integrable X μ) : Integrable (fun ω => negative (X ω)) μ :=
  hX.norm.mono' (negative_measurable.comp_aemeasurable hX.aemeasurable).aestronglyMeasurable
    (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ negative _ from
        le_max_left _ _),Real.norm_eq_abs]
      exact negative_le _)

theorem mean_abs_le (hX : MemLp X 2 μ) : (∫ ω, |X ω| ∂μ) ≤ √(∫ ω, X ω^2 ∂μ) := by
  have h₀ : Integrable (fun _ : Ω => (1:ℝ)) μ := integrable_const _
  have h₁ := (hX.integrable (by norm_num)).abs
  have hc := integral_cauchy h₀ h₁ hX.integrable_sq
    (Eventually.of_forall (fun ω => ⟨zero_le_one,sq_nonneg _,by rw [sq_abs,one_mul]⟩))
  rw [integral_const,probReal_univ,one_smul,one_mul] at hc
  exact (le_abs_self _).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hc)

theorem mean_negative_wrap (hD : 0 < D) (hX : MemLp X 2 μ) :
    |(∫ ω, negative (X ω) ∂μ)-(∫ ω, negative (wrap D (X ω)) ∂μ)| ≤
      (∫ ω, X ω^2 ∂μ)/D := by
  have hi := hX.integrable (by norm_num)
  have hw : Integrable (fun ω => wrap D (X ω)) μ := by
    apply hi.mono ((wrap_measurable D).comp_aemeasurable hi.aemeasurable).aestronglyMeasurable
    exact Eventually.of_forall (fun ω => by simpa using wrap_abs hD (X ω))
  have ha := negative_integrable hi
  have hb := negative_integrable hw
  rw [← integral_sub ha hb,← integral_div]
  apply abs_integral_le_integral_abs.trans
  exact integral_mono (ha.sub hb).abs (hX.integrable_sq.div_const _)
    (fun ω => negative_wrap hD (X ω))

theorem lifted_deficit (hD : 0 < D) (hX : MemLp X 2 μ) (hZ : MemLp Z 2 μ)
    (hY : MemLp Y 2 ν) (hp : 0 ≤ᵐ[μ] X)
    (hl : IdentDistrib (fun ξ => wrap D (Y ξ)) (fun ω => wrap D (X ω + Z ω)) ν μ) :
    (∫ ξ, negative (Y ξ) ∂ν) ≤
      √(∫ ω, Z ω^2 ∂μ)+((∫ ξ, Y ξ^2 ∂ν)+2*(∫ ω, X ω^2 ∂μ)+2*(∫ ω, Z ω^2 ∂μ))/D := by
  have hs := hX.add hZ
  have ha := (abs_le.mp (mean_negative_wrap hD hY)).2
  have hb := (abs_le.mp (mean_negative_wrap hD hs)).1
  have he := (hl.comp negative_measurable).integral_eq
  have hz := (hZ.integrable (by norm_num)).abs
  have hd := integral_mono_ae (negative_integrable (hs.integrable (by norm_num))) hz
    (by
      filter_upwards [hp] with ω hω
      change max 0 (-(X ω+Z ω)) ≤ |Z ω|
      change 0 ≤ X ω at hω
      exact max_le (abs_nonneg _) (by linarith [neg_le_abs (Z ω)]))
  have hi := integral_mono hs.integrable_sq ((hX.integrable_sq.const_mul 2).add
    (hZ.integrable_sq.const_mul 2)) (by
      intro ω
      simp only [Pi.add_apply]
      nlinarith [sq_nonneg (X ω-Z ω)])
  simp only [Pi.add_apply,Function.comp_apply] at hb he hd hi
  rw [integral_add (hX.integrable_sq.const_mul 2) (hZ.integrable_sq.const_mul 2),
    integral_const_mul,integral_const_mul] at hi
  have hq := div_le_div_of_nonneg_right hi hD.le
  simp only [add_div] at hq ⊢
  linarith only [ha,hb,he,hd,hq,mean_abs_le hZ]

end RegularCapacity.Endpoint
end
