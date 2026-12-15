import RegularCapacity.Columns.Equation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Two identities for twice differentiable tests

Integrating the triangular density against the second derivative
gives the centered second difference. The quadratic density yields
the difference between the sign average and the uniform average.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Positive

open MeasureTheory Set Filter Topology
open Columns

def tent (x : ℝ) := 1-|x|
def parabola (x : ℝ) := 3/4*(1-x^2)
def early (x : ℝ) := 2*tent x-parabola x

theorem cont_tent : Continuous tent := by unfold tent; fun_prop
theorem cont_parabola : Continuous parabola := by unfold parabola; fun_prop
theorem cont_early : Continuous early := by unfold early tent parabola; fun_prop

variable (T : Test)

theorem cont_first : Continuous T.d :=
  continuous_iff_continuousAt.mpr fun x => (T.second x).continuousAt

theorem by_parts {u u' : ℝ → ℝ} (h : ∀ x, HasDerivAt u (u' x) x)
    (hc : Continuous u') (a b : ℝ) :
    (∫ x in a..b, u x*T.dd x) =
      u b*T.d b-u a*T.d a-∫ x in a..b, u' x*T.d x :=
  intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x _ => h x) (fun x _ => T.second x)
    (hc.intervalIntegrable _ _) (T.continuous.intervalIntegrable _ _)

theorem linear_parts {a b c d : ℝ} :
    (∫ x in a..b, (c+d*x)*T.dd x) =
      (c+d*b)*T.d b-(c+d*a)*T.d a-d*(T.f b-T.f a) := by
  have h (x : ℝ) : HasDerivAt (fun y => c+d*y) d x := by
    simpa using ((hasDerivAt_id' x).const_mul d).const_add c
  have ht : (∫ x in a..b, T.d x) = T.f b - T.f a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => T.first x)
      ((cont_first T).intervalIntegrable _ _)
  rw [by_parts T (u' := fun _ => d) h continuous_const,
    intervalIntegral.integral_const_mul, ht]

theorem tent_id :
    (∫ x in (-1:ℝ)..1, tent x*T.dd x) = T.f (-1)+T.f 1-2*T.f 0 := by
  have h : ∀ a b, IntervalIntegrable (fun x => tent x*T.dd x) volume a b :=
    (cont_tent.mul T.continuous).intervalIntegrable (μ := volume)
  have h₁ : (∫ x in (-1:ℝ)..0, tent x*T.dd x) =
      ∫ x in (-1:ℝ)..0, (1+1*x)*T.dd x := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 0)]
    intro x hx
    dsimp only [tent]
    rw [abs_of_nonpos hx.2]; ring
  have h₂ : (∫ x in (0:ℝ)..1, tent x*T.dd x) =
      ∫ x in (0:ℝ)..1, (1+(-1)*x)*T.dd x := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro x hx
    dsimp only [tent]
    rw [abs_of_nonneg hx.1]; ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (h _ 0) (h 0 _),h₁,h₂,
    linear_parts,linear_parts]
  ring

theorem parabola_id :
    (∫ x in (-1:ℝ)..1, parabola x*T.dd x) =
      3/2*(T.f 1+T.f (-1)-(∫ x in (-1:ℝ)..1, T.f x)) := by
  have hu (x : ℝ) : HasDerivAt parabola ((-3/2)*x) x := by
    have h := (((hasDerivAt_id' x).pow 2).const_sub 1).const_mul (3/4)
    simp at h
    rw [show (-3/2)*x = -(3/4*(2*x)) by ring]
    exact h
  have hv (x : ℝ) : HasDerivAt (fun x => (-3/2)*x) (-3/2) x := by
    simpa using (hasDerivAt_id' x).const_mul (-3/2)
  have hh := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := -1) (b := 1) (u' := fun _ => -3/2) (v' := T.d) (fun x _ => hv x)
    (fun x _ => T.first x) (continuous_const.intervalIntegrable _ _)
    ((cont_first T).intervalIntegrable _ _)
  rw [by_parts T (u' := fun x => (-3/2)*x) hu (by fun_prop),hh,
    intervalIntegral.integral_const_mul,parabola,parabola]
  ring
end RegularCapacity.Positive
end
