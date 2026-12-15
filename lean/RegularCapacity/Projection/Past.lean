import RegularCapacity.Projection.Pairing
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Orthogonal projections onto the revealed past

H is the terminal observation space. In the application it is
L² of the canonical Brownian path. Its isometric image in J lets
us test the row variable on the enlarged sample space.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Projection

open MeasureTheory Filter Topology
open scoped InnerProductSpace

variable {μ : Measure ℝ} [IsFiniteMeasure μ]
variable {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [NormedAddCommGroup J] [InnerProductSpace ℝ J]
variable [CompleteSpace H] [CompleteSpace J]

structure Past (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  space : ℝ → Submodule ℝ H
  increasing : Monotone space
  [project : ∀ r, (space r).HasOrthogonalProjection]

attribute [instance] Past.project

namespace Past

variable (F : Past H)

def predict (r : ℝ) (x : H) : H := (F.space r).starProjection x

def residual (r : ℝ) (x : H) : H := x - F.predict r x

omit [CompleteSpace H] in
theorem orthogonal (r : ℝ) (x : H) : F.residual r x ∈ (F.space r)ᗮ :=
  Submodule.sub_starProjection_mem_orthogonal x

omit [CompleteSpace H] in
theorem residual_inner (r : ℝ) (x : H) :
    ⟪x,F.residual r x⟫_ℝ = ‖F.residual r x‖^2 := by
  have h := ((F.space r).mem_orthogonal _).mp (F.orthogonal r x)
    _ ((F.space r).starProjection_apply_mem x)
  rw [← real_inner_self_eq_norm_sq]
  conv_rhs => lhs; rw [residual,predict]
  rw [inner_sub_left,h,sub_zero]

omit [CompleteSpace H] in
theorem earlier {s r : ℝ} (h : s ≤ r) (x : H) :
    F.predict s (F.residual r x) = 0 := by
  have hz := ((F.space r).mem_orthogonal _).mp (F.orthogonal r x)
    _ (F.increasing h ((F.space s).starProjection_apply_mem (F.residual r x)))
  have he := ((F.space s).mem_orthogonal _).mp (F.orthogonal s (F.residual r x))
    _ ((F.space s).starProjection_apply_mem (F.residual r x))
  change ⟪F.predict s (F.residual r x),F.residual r x-F.predict s (F.residual r x)⟫_ℝ = 0 at he
  rw [inner_sub_right,real_inner_self_eq_norm_sq] at he
  change ⟪F.predict s (F.residual r x),F.residual r x⟫_ℝ = 0 at hz
  rw [hz,zero_sub,neg_eq_zero] at he
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp he)

end Past

def correction (i : H →ₗᵢ[ℝ] J) (Y : J) (Z : H) :=
  (ContinuousLinearMap.adjoint i.toContinuousLinearMap) Y - Z

theorem correction_inner (i : H →ₗᵢ[ℝ] J) (Y : J) (Z ξ : H) :
    ⟪correction i Y Z,ξ⟫_ℝ = ⟪Y,i ξ⟫_ℝ - ⟪Z,ξ⟫_ℝ := by
  rw [correction,inner_sub_left,ContinuousLinearMap.adjoint_inner_left]
  rfl

end RegularCapacity.Projection
end
