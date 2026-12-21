import RegularCapacity.Sobolev.Primitive
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# A pointwise estimate for absolutely continuous functions on Gaussian lines
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Poincare

open MeasureTheory Filter Topology Set
open ProbabilityTheory
open Smoothing (normal energy)
open scoped Real
variable {f d : ℝ → ℝ} {a b r s : ℝ}

theorem cauchy (hab : a ≤ b) (hf : IntervalIntegrable d volume a b)
    (hs : IntervalIntegrable (fun x => d x ^ 2) volume a b) :
    (∫ x in a..b, d x)^2 ≤ (b-a) * ∫ x in a..b, d x ^ 2 := by
  rcases hab.eq_or_lt with he|ht
  · subst b
    simp
  let c := (∫ x in a..b, d x)/(b-a)
  have h := intervalIntegral.integral_mono_on hab
    ((hf.const_mul (2*c)).sub (intervalIntegrable_const (c := c^2))) hs
    (fun x _ => by nlinarith only [sq_nonneg (c-d x)])
  rw [intervalIntegral.integral_sub (hf.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul] at h
  have hb := sub_pos.mpr ht
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h hb.le)
  have he : (∫ x in a..b, d x) = c*(b-a) := (div_mul_cancel₀ _ hb.ne').symm
  rw [he]
  exact le_of_eq (by ring)

theorem signed (hf : ∀ a b, IntervalIntegrable d volume a b)
    (hs : ∀ a b, IntervalIntegrable (fun x => d x ^ 2) volume a b) (x : ℝ) :
    (∫ z in (0:ℝ)..x, d z)^2 ≤ x * ∫ z in (0:ℝ)..x, d z ^ 2 := by
  rcases le_total 0 x with h|h
  · simpa using cauchy h (hf _ _) (hs _ _)
  rw [intervalIntegral.integral_symm,intervalIntegral.integral_symm (f := fun z => d z ^ 2),
    neg_sq,mul_neg,← neg_mul]
  simpa using cauchy h (hf _ _) (hs _ _)

theorem shift (hf : ∀ a b, AbsolutelyContinuousOnInterval f a b) (a b x : ℝ) :
    f (a+b*x) - f a = b * ∫ z in (0:ℝ)..x, deriv f (a+b*z) := by
  by_cases hb : b = 0
  · simp [hb]
  rw [intervalIntegral.integral_comp_add_mul (deriv f) hb,smul_eq_mul,
    mul_inv_cancel_left₀ hb,mul_zero,add_zero,(hf _ _).integral_deriv_eq_sub]

end RegularCapacity.Poincare
end
