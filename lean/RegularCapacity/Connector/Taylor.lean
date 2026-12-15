import RegularCapacity.Flow.Lower

/-!
# The rate law for the linear interpolation between martingale marginals
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Connector

open MeasureTheory Filter Topology Set
open Columns Flow
open scoped Real
variable {x y r t s : ℝ}

def point (x y r : ℝ) := x+r*(y-x)
def weight (x y r : ℝ) := 2*(1-r)*(y-x)^2
def remainder (T : Test) (x y : ℝ) := T.f y - T.f x - T.d x * (y-x)
def primitive (T : Test) (x y r : ℝ) :=
  T.f (point x y r) + (1-r)*(y-x)*T.d (point x y r)

theorem point_bound (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hr : r ∈ Icc (0:ℝ) 1) :
    ‖point x y r‖ ≤ 1 := by
  rw [show point x y r = (1-r)*x+r*y by unfold point; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Real.norm_of_nonneg hr.1,Real.norm_of_nonneg (sub_nonneg.mpr hr.2)]
  linarith only [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hr.2),
    mul_le_mul_of_nonneg_left hy hr.1]

theorem weight_range (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hr : r ∈ Icc (0:ℝ) 1) :
    weight x y r ∈ Icc (0:ℝ) 8 := by
  have hp := sub_nonneg.mpr hr.2
  have he : (y-x)^2 ≤ 4 := by
    have hh := (norm_sub_le y x).trans (add_le_add hy hx)
    simpa [Real.norm_eq_abs,sq_abs,show ((1:ℝ)+1)^2 = 4 by norm_num] using pow_le_pow_left₀ (norm_nonneg _) hh 2
  unfold weight
  exact ⟨by positivity,(mul_le_mul (show 2*(1-r) ≤ 2 by linarith [hr.1]) he
    (sq_nonneg _) (by norm_num)).trans (by norm_num)⟩

theorem primitive_deriv (T : Test) (x y r : ℝ) :
    HasDerivAt (primitive T x y) (T.dd (point x y r)*weight x y r/2) r := by
  have h : HasDerivAt (point x y) (y-x) r := by
    simpa only [one_mul] using! (((hasDerivAt_id' r).mul_const (y-x)).const_add x)
  have hd := ((T.first _).comp r h).add
    ((((hasDerivAt_id' r).const_sub 1).mul_const (y-x)).mul ((T.second _).comp r h))
  convert hd using 1 <;> try rfl
  simp only [weight,Function.comp_apply]
  ring

theorem identity (T : Test) (x y : ℝ) :
    (∫ r in Ioc (0:ℝ) 1, T.dd (point x y r)*weight x y r) = 2*remainder T x y := by
  have hc := continuous_iff_continuousAt.mpr fun r => (primitive_deriv T x y r).continuousAt
  have hg : Continuous (fun r => T.dd (point x y r)*weight x y r/2) :=
    ((T.continuous.comp (show Continuous (point x y) by unfold point; fun_prop)).mul
      (show Continuous (weight x y) by unfold weight; fun_prop)).div_const 2
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc.continuousOn
    (fun r _ => primitive_deriv T x y r) (hg.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_of_le zero_le_one,integral_div] at h
  simp only [primitive,point,sub_self,zero_mul,one_mul,add_zero,sub_zero,add_sub_cancel] at h
  unfold remainder point
  linarith

end RegularCapacity.Connector
end
