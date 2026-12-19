import RegularCapacity.Rigidity.Gain

/-!
# Strict gain whenever the conditional residual is nonzero
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Rigidity

open MeasureTheory Filter Topology Set
open Columns Flow Connector
open Smoothing (normal)
open scoped Real
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X G Y W : Ω → ℝ} {M N : Law} {F : Signal}

theorem vanishes (h : Joint μ X G Y M N) (hf : Predicts μ X G Y F)
    (hn : Cov (bias μ (error X G Y F)) Prod.snd (Y ∘ Prod.fst) ≤ 0) :
    Y =ᵐ[μ] F.f ∘ pair X G := by
  have he := residual h F
  have hi : Integrable (fun ω => error X G Y F ω ^ 2) μ := by
    simp only [sq]
    exact he.int.mul_bdd he.measurable.aestronglyMeasurable he.bound
  have hs : ∀ᵐ ω ∂μ, 0 ≤ error X G Y F ω ^ 2 := Eventually.of_forall fun _ => sq_nonneg _
  simp only [Function.comp_def] at hn
  rw [cov_gain he h.last, reveal_integral h hf] at hn
  have hz : (∫ ω, error X G Y F ω ^ 2 ∂μ) = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae hs)
    exact le_of_not_gt fun hp => (mul_pos (mul_pos two_pos hp) gain_pos).not_ge hn
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hs hi).mp hz] with ω hw
  have hh : error X G Y F ω = 0 := sq_eq_zero_iff.mp hw
  simp only [Function.comp_apply]
  unfold error at hh
  linarith

theorem normal_direction {c d : ℝ}
    (h : ∀ a b : ℝ, a^2 + b^2 = 1 → a*c + b*d ≤ c) : d ≤ 0 := by
  by_contra! hd
  let r := √(c^2+d^2)
  have hp : 0 < r := Real.sqrt_pos.2 (by positivity)
  have he : r^2 = c^2 + d^2 := Real.sq_sqrt (by positivity)
  have hh : (c/r)^2 + (d/r)^2 = 1 := by
    rw [div_pow,div_pow,← add_div,← he,div_self (by positivity)]
  have hx := h _ _ hh
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_le_iff₀ hp] at hx
  have hy : c < r := by nlinarith [sq_pos_of_pos hd]
  nlinarith [mul_lt_mul_of_pos_right hy hp]

end RegularCapacity.Rigidity
end
