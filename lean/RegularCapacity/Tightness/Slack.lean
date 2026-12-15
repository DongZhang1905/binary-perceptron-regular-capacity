import RegularCapacity.Tightness.Correction
import RegularCapacity.Columns.Concavity

/-!
# Paying for a load increase on all remaining intervals
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Tightness

open MeasureTheory Filter Topology Set
open Columns Projection RegularCapacity.Positive

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x y : E}
variable {θ a U V : ℝ}

theorem blend_norm (hθ : 0 ≤ θ) (hh : 4*θ ≤ 1) (x y : E) :
    ‖blend θ x y‖ ≤ (1-4*θ)*‖x‖ + 4*θ*‖y‖ := by
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.2 hh),abs_of_nonneg (by positivity : 0 ≤ 4*θ)]

theorem square_convex (hθ : 0 ≤ θ) (hh : 4*θ ≤ 1) (x y : E) :
    ‖blend θ x y‖^2 ≤ (1-4*θ)*‖x‖^2 + 4*θ*‖y‖^2 := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (blend_norm hθ hh x y) 2).trans
  have hc := mul_nonneg (mul_nonneg hθ (sub_nonneg.mpr hh)) (sq_nonneg (‖x‖ - ‖y‖))
  linarith only [hc]

/-- The old contribution loses a factor 1−4θ. The auxiliary one
uses the θ² part of the mixed column budget. -/
theorem increase (ha : 0 ≤ a) (hu : a ≤ 2)
    (hθ : 0 ≤ θ) (hs : θ ≤ 1/1024000)
    (hx : a*‖x‖^2 ≤ U) (hy : ‖y‖^2 ≤ 64000*θ^2*V) (hv : 0 ≤ V) :
    a*(1+θ)*‖blend θ x y‖^2 ≤ (1-θ)^2*U+θ^2*V := by
  have hh : 4*θ ≤ 1 := by linarith
  have ht : 0 ≤ 1+θ := by positivity
  have ho : (1+θ)*(1-4*θ) ≤ (1-θ)^2 := by nlinarith
  have hc : a*(1+θ) ≤ 4 :=
    (mul_le_mul hu (by linarith : 1+θ ≤ 2) ht (by norm_num)).trans (by norm_num)
  apply (mul_le_mul_of_nonneg_left (square_convex hθ hh x y) (mul_nonneg ha ht)).trans
  rw [mul_add]
  apply add_le_add
  · apply le_trans _ (mul_le_mul_of_nonneg_left hx (sq_nonneg _))
    linarith only [mul_le_mul_of_nonneg_right ho (mul_nonneg ha (sq_nonneg ‖x‖))]
  · apply (mul_le_mul hc (mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ 4*θ))
      (by positivity) (by norm_num)).trans
    linarith only [mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ θ^2*V)]

theorem residual_blend (F : Past E) (r θ : ℝ) (x y : E) :
    F.residual r (blend θ x y) = blend θ (F.residual r x) (F.residual r y) := by
  simp only [Past.residual,Past.predict,blend,map_add,map_smul,smul_sub]
  abel

theorem residual_limit {δ t : ℝ} {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1)
    (ht : t ≤ (80*δ^2*(1-r))^2) :
    t ≤ 64000*(δ^2)^2*capacityAt examplePath.h r := by
  apply ht.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (budget hr) (by positivity : 0 ≤ 64000*(δ^2)^2))
  exact le_of_eq (by ring)

end RegularCapacity.Tightness
end
