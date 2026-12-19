import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Signing a Gaussian first moment by pairing reflected samples
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Gordon

open MeasureTheory Filter Topology Set
open ProbabilityTheory
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def flip (u : E) := (ℝ ∙ u)ᗮ.reflection

theorem flip_u (u : E) : flip u u = -u := by
  rw [flip, Submodule.reflection_orthogonal_apply, Submodule.reflection_mem_subspace_eq_self]
  exact Submodule.mem_span_singleton_self u

theorem flip_dot (u z : E) : ⟪u,flip u z⟫ = -⟪u,z⟫ := by
  have h := (flip u).inner_map_map u z
  rw [flip_u,inner_neg_left] at h
  exact neg_eq_iff_eq_neg.mp h

theorem flip_eval (u v z : E) :
    ⟪v,flip u z⟫ = ⟪v,z⟫ - 2 * (⟪u,z⟫ / ‖u‖^2) * ⟪v,u⟫ := by
  rw [flip,Submodule.reflection_orthogonal_apply,Submodule.reflection_singleton_apply,
    inner_neg_right,inner_sub_right,two_smul,inner_add_right,real_inner_smul_right]
  simp only [RCLike.ofReal_real_eq_id,id_eq]
  ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem paired (u : E) {g : E → ℝ}
    (hi : Integrable (fun z => g z * ⟪u,z⟫) (stdGaussian E))
    (hg : ∀ z, 0 ≤ ⟪u,z⟫ → g (flip u z) ≤ g z) :
    0 ≤ ∫ z, g z * ⟪u,z⟫ ∂stdGaussian E := by
  let f (z : E) := g z * ⟪u,z⟫
  have hp (z : E) (h : 0 ≤ ⟪u,z⟫) : 0 ≤ f z + f (flip u z) := by
    dsimp [f]
    rw [flip_dot,mul_neg,← sub_eq_add_neg,← sub_mul]
    exact mul_nonneg (sub_nonneg.mpr (hg z h)) h
  have hh (z : E) : 0 ≤ f z + f (flip u z) := by
    rcases le_total 0 ⟪u,z⟫ with h|h
    · exact hp z h
    have hr := hp (flip u z) (by rw [flip_dot]; exact neg_nonneg.mpr h)
    rw [show flip u (flip u z) = z from Submodule.reflection_reflection _ _,add_comm] at hr
    exact hr
  have hm := (flip u).continuous.measurable
  have hi' : Integrable f ((stdGaussian E).map (flip u)) := by rw [stdGaussian_map]; exact hi
  have he := integral_map hm.aemeasurable hi'.aestronglyMeasurable
  rw [stdGaussian_map] at he
  have hsum := integral_nonneg (μ := stdGaussian E) hh
  rw [integral_add (show Integrable f (stdGaussian E) from hi)
    (show Integrable (fun z => f (flip u z)) (stdGaussian E) from hi'.comp_measurable hm)] at hsum
  change 0 ≤ ∫ z, f z ∂stdGaussian E
  rw [← he] at hsum
  linarith

end RegularCapacity.Gordon
end
