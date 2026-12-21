import RegularCapacity.Poincare.Hardy

/-!
# Gaussian Poincaré inequality for affine slices with a locally absolutely continuous profile
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Poincare

open MeasureTheory Filter Topology Set
open ProbabilityTheory
open Smoothing (normal energy)
open scoped Real
variable {f d : ℝ → ℝ} {a b r s : ℝ}

theorem slice (hf : ∀ x y, AbsolutelyContinuousOnInterval f x y)
    (hv : MemLp (fun y => f (a+b*y)) 2 normal)
    (hd : MemLp (fun y => deriv f (a+b*y)) 2 normal) :
    variance (fun y => f (a+b*y)) normal ≤ b^2 * energy (fun y => deriv f (a+b*y)) := by
  let g := fun y => f (a+b*y)
  let d := fun y => deriv f (a+b*y)
  have h : MemLp (fun y => g y - f a) 2 normal := hv.sub (memLp_const (f a))
  have h₁ := anchored (hd.const_mul b) h (fun x => by
    rw [intervalIntegral.integral_const_mul]
    exact shift hf a b x)
  rw [← variance_sub_const hv.aestronglyMeasurable (f a)]
  refine (variance_le_expectation_sq h.aestronglyMeasurable).trans (h₁.trans ?_)
  unfold energy
  rw [← integral_const_mul]
  exact le_of_eq (integral_congr_ae (Eventually.of_forall fun y => mul_pow _ _ _))

end RegularCapacity.Poincare
end
