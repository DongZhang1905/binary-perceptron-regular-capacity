import RegularCapacity.Endpoint.Dual
import RegularCapacity.Spectral.Diagonal
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Approximation of bounded tests with their range constraints

Row tests have compact support. Column tests are strictly positive
and bounded away from zero. The two classes of tests require different
behavior outside the approximating compact set.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Endpoint

open Spectral

open MeasureTheory Filter Topology

variable {μ : Measure ℝ} [IsFiniteMeasure μ]
variable {c C ε : ℝ} {f : ℝ → ℝ}

def clip (c C y : ℝ) := max c (min C y)

theorem clip_range (h : c ≤ C) (y : ℝ) : clip c C y ∈ Set.Icc c C :=
  ⟨le_max_left _ _,max_le h (min_le_left _ _)⟩

theorem clip_error {x : ℝ} (hx : x ∈ Set.Icc c C) (y : ℝ) :
    |x-clip c C y| ≤ |x-y| := by
  unfold clip
  rcases le_total y c with h|h
  · rw [max_eq_left ((min_le_right _ _).trans h),abs_of_nonneg (sub_nonneg.mpr hx.1),
      abs_of_nonneg (sub_nonneg.mpr (h.trans hx.1))]
    linarith
  rcases le_total C y with hh|hh
  · rw [min_eq_left hh,max_eq_right (hx.1.trans hx.2),
      abs_of_nonpos (sub_nonpos.mpr hx.2),abs_of_nonpos (sub_nonpos.mpr (hx.2.trans hh))]
    linarith
  rw [min_eq_right hh,max_eq_right h]

theorem bounded_integrable (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hf : Measurable f) (h : ∀ x, |f x| ≤ C) : Integrable f μ :=
  (integrable_const C).mono' hf.aestronglyMeasurable
    (Eventually.of_forall fun x => by simp only [Real.norm_eq_abs]; exact h x)

theorem range_integrable (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hc : 0 ≤ c) (hf : Measurable f) (h : ∀ x, f x ∈ Set.Icc c C) : Integrable f μ :=
  bounded_integrable μ hf (C := C) fun x => by
    rw [abs_of_nonneg (hc.trans (h x).1)]
    exact (h x).2

theorem continuous_approx [μ.Regular] (he : 0 < ε) (hc : 0 ≤ c)
    (hf : Measurable f) (h : ∀ x, f x ∈ Set.Icc c C) :
    ∃ g : ℝ → ℝ, Continuous g ∧ (∀ x, g x ∈ Set.Icc c C) ∧
      (c = 0 → HasCompactSupport g) ∧ (∫ x, |f x-g x| ∂μ) ≤ ε := by
  have hi := range_integrable μ hc hf h
  obtain ⟨q,hk,hε,hq,hqi⟩ := hi.exists_hasCompactSupport_integral_sub_le he
  let g := fun x => clip c C (q x)
  have hg : Continuous g := continuous_const.max (continuous_const.min hq)
  have hC := (h 0).1.trans (h 0).2
  have hb : ∀ x, g x ∈ Set.Icc c C := fun _ => clip_range hC _
  refine ⟨g,hg,hb,?_,?_⟩
  · intro hz
    have hh : clip c C 0 = 0 := by
      have hC' : 0 ≤ C := hc.trans hC
      simp [clip,hz,hC']
    exact hk.comp_left hh
  · apply le_trans _ hε
    apply integral_mono (hi.sub (range_integrable μ hc hg.measurable hb)).abs (hi.sub hqi).norm
    intro x
    simp only [Real.norm_eq_abs]
    exact clip_error (h x) (q x)

theorem clipped_sequence [μ.Regular] (hc : 0 ≤ c)
    (hf : Measurable f) (h : ∀ x, f x ∈ Set.Icc c C) :
    ∃ g : ℕ → ℝ → ℝ, (∀ n, Continuous (g n)) ∧ (∀ n x, g n x ∈ Set.Icc c C) ∧
      (c = 0 → ∀ n, HasCompactSupport (g n)) ∧
      Tendsto (fun n => ∫ x, |f x-g n x| ∂μ) atTop (𝓝 0) := by
  choose g hg hb hk he using fun n =>
    continuous_approx (μ := μ) (accuracy_pos n) hc hf h
  exact ⟨g,hg,hb,fun hz n => hk n hz,
    squeeze_zero (fun _ => integral_nonneg (fun _ => abs_nonneg _)) he accuracy_zero⟩

theorem integral_approx {g : ℕ → ℝ → ℝ} {F : ℝ → ℝ → ℝ} {K : ℝ}
    (hc : 0 ≤ c) (hf : Measurable f) (hb : ∀ x, f x ∈ Set.Icc c C)
    (hg : ∀ n, Continuous (g n)) (hbg : ∀ n x, g n x ∈ Set.Icc c C)
    (he : Tendsto (fun n => ∫ x, |f x-g n x| ∂μ) atTop (𝓝 0))
    (hi : ∀ q : ℝ → ℝ, Measurable q → (∀ x, q x ∈ Set.Icc c C) →
      Integrable (fun x => F x (q x)) μ)
    (hl : ∀ x y z, y ∈ Set.Icc c C → z ∈ Set.Icc c C →
      |F x y - F x z| ≤ K*|y-z|) :
    Tendsto (fun n => ∫ x, F x (g n x) ∂μ) atTop (𝓝 (∫ x, F x (f x) ∂μ)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have ht := he.const_mul K
  rw [mul_zero] at ht
  apply squeeze_zero (fun _ => dist_nonneg) _ ht
  intro n
  have h₀ := hi f hf hb
  have h₁ := hi _ (hg n).measurable (hbg n)
  rw [dist_comm,Real.dist_eq,← integral_sub h₀ h₁,← integral_const_mul]
  apply (abs_integral_le_integral_abs).trans
  apply integral_mono (h₀.sub h₁).abs
    (((range_integrable μ hc hf hb).sub
      (range_integrable μ hc (hg n).measurable (hbg n))).abs.const_mul _)
  exact fun x => hl x _ _ (hb x) (hbg n x)

end RegularCapacity.Endpoint
end
