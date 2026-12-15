import RegularCapacity.Heat.Normal

/-!
# Gaussian integration by parts for bounded differentiable tests
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Flow

open MeasureTheory Filter Topology Set
open ProbabilityTheory Heat Columns
open Smoothing (normal)
open scoped Real
variable {t s x y g d : ℝ} {f : ℝ → ℝ}

theorem stein {p q : ℝ → ℝ} {C K : ℝ} (hp : ∀ x, HasDerivAt p (q x) x)
    (hq : Continuous q) (hb : ∀ x, ‖p x‖ ≤ C) (hd : ∀ x, ‖q x‖ ≤ K) :
    (∫ g, g * p g ∂normal) = ∫ g, q g ∂normal := by
  have hc : Continuous p := continuous_iff_continuousAt.mpr fun x => (hp x).continuousAt
  have hi : Integrable (fun x => p (0+x)) normal :=
    (integrable_const C).mono' (hc.comp (continuous_const.add continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun g => hb (0+g))
  have ht : HasDerivAt (fun x => ∫ g, p (x+g) ∂normal)
      (∫ g, q (0+g) ∂normal) 0 :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := normal)
      (F := fun x g => p (x+g)) (F' := fun x g => q (x+g)) univ_mem
      (Eventually.of_forall fun x => (hc.comp (continuous_const.add continuous_id)).aestronglyMeasurable)
      hi (hq.comp (continuous_const.add continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun g x _ => hd (x+g)) (integrable_const K)
      (Eventually.of_forall fun g x _ => by
        simpa only [Function.comp_def,mul_one] using! (hp (x+g)).comp x ((hasDerivAt_id' x).add_const g))).2
  have h := first (of_bound hc.measurable hb) zero_lt_one 0
  have he : conv k p 1 = fun x => ∫ g, p (x+g) ∂normal := by
    ext x; simp [normal_eq hc.measurable zero_lt_one]
  rw [he,normal_first hc.measurable zero_lt_one] at h
  simpa using h.unique ht

theorem bounded_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : Ω → ℝ} {C : ℝ} (hp : ∀ x, ‖p x‖ ≤ C) : ‖∫ x, p x ∂μ‖ ≤ C := by
  simpa using norm_integral_le_of_norm_le_const (μ := μ) (f := p) (Eventually.of_forall hp)

theorem integ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {p : Ω → ℝ} {C : ℝ} (hm : Measurable p) (hp : ∀ x, ‖p x‖ ≤ C) :
    Integrable p μ :=
  (integrable_const C).mono' hm.aestronglyMeasurable (Eventually.of_forall hp)

end RegularCapacity.Flow
end
