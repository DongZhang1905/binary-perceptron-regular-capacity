import RegularCapacity.Sobolev.Primitive
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Smooth averages supported on a one-sided interval
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.WeakDerivative

open MeasureTheory Filter Topology Set
open Smoothing (normal energy)
open scoped ContDiff
variable {f g p F : ℝ → ℝ} {a b l r x y u v c : ℝ}

/-- A smooth transition from zero at l to one at r. -/
def step (l r t : ℝ) := Real.smoothTransition ((t-l)/(r-l))

theorem smooth (l r : ℝ) : ContDiff ℝ ∞ (step l r) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem diff (l r : ℝ) : Differentiable ℝ (step l r) :=
  (smooth _ _).differentiable (by simp)

theorem deriv_cont (l r : ℝ) : Continuous (deriv (step l r)) :=
  (smooth l r).continuous_deriv (by simp)

theorem low (hlr : l < r) (hx : x ≤ l) : step l r x = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_nonneg.2 hlr.le))

theorem high (hlr : l < r) (hx : r ≤ x) : step l r x = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.2 hlr)).mpr (sub_le_sub_right hx _))

theorem pos (hlr : l < r) (x : ℝ) : 0 ≤ deriv (step l r) x := by
  have hm : Monotone (step l r) := fun _ _ h => Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_right h _) (sub_nonneg.2 hlr.le))
  exact hm.deriv_nonneg

theorem outside (hlr : l < r) (hx : x ∉ Icc l r) : deriv (step l r) x = 0 := by
  rw [mem_Icc,not_and_or] at hx
  rcases hx with h|h
  · have he : step l r =ᶠ[𝓝 x] (fun _ => 0) :=
      (gt_mem_nhds (lt_of_not_ge h)).mono fun _ ht => low hlr ht.le
    rw [he.deriv_eq,deriv_const]
  have he : step l r =ᶠ[𝓝 x] (fun _ => 1) :=
    (lt_mem_nhds (lt_of_not_ge h)).mono fun _ ht => high hlr ht.le
  rw [he.deriv_eq,deriv_const]

theorem mass (hlr : l < r) (ha : a ≤ l) (hb : r ≤ b) :
    (∫ t in a..b, deriv (step l r) t) = 1 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => (diff l r t).hasDerivAt)
    ((deriv_cont l r).intervalIntegrable _ _),low hlr ha,high hlr hb,sub_zero]

end RegularCapacity.WeakDerivative
end
