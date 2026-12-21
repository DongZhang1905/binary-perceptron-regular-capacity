import RegularCapacity.Heat.Normal
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Separating one Gaussian coordinate from its orthogonal complement
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.HeatSpace

open MeasureTheory Filter Topology Set
open ProbabilityTheory InnerProductSpace
open scoped RealInnerProductSpace Real
open Smoothing (normal)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {u : E} {p : E → ℝ}

def remainder (u : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - (innerSL ℝ u).smulRight u

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem rest (u z : E) : remainder u z = z - ⟪u,z⟫ • u := rfl

theorem unit_law (hu : ‖u‖ = 1) :
    MeasurePreserving (fun z => ⟪u,z⟫) (stdGaussian E) normal := by
  let L := toDual ℝ E u
  have hn : ‖L‖ = 1 := ((toDual ℝ E).norm_map u).trans hu
  have h : HasGaussianLaw L (stdGaussian E) := IsGaussian.hasGaussianLaw_id.map L
  refine ⟨L.continuous.measurable,?_⟩
  change (stdGaussian E).map L = normal
  rw [h.map_eq_gaussianReal,variance_dual_stdGaussian,integral_strongDual_stdGaussian,hn]
  simp [normal]

theorem independent (hu : ‖u‖ = 1) :
    IndepFun (remainder u) (fun z => ⟪u,z⟫) (stdGaussian E) := by
  have h : HasGaussianLaw (fun z => (remainder u z,⟪u,z⟫)) (stdGaussian E) :=
    IsGaussian.hasGaussianLaw_id.map ((remainder u).prod (innerSL ℝ u))
  apply h.indepFun_of_covariance_inner
  intro x y
  have he : (fun z => ⟪x,remainder u z⟫) = fun z => ⟪remainder u x,z⟫ := by
    funext z
    rw [rest,rest,inner_sub_right,inner_sub_left,real_inner_smul_left,real_inner_smul_right,
      real_inner_comm u x,mul_comm]
  have hy : (fun z => ⟪y,⟪u,z⟫⟫) = fun z => ⟪y • u,z⟫ := by
    funext z
    rw [real_inner_smul_left,RCLike.inner_apply]
    simp [mul_comm]
  rw [he,hy,← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,covarianceBilin_stdGaussian,
    innerSL_apply_apply,rest,real_inner_smul_right,inner_sub_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,hu,real_inner_comm x u]
  ring

def transverse (u : E) := (stdGaussian E).map (remainder u)

instance (u : E) : IsProbabilityMeasure (transverse u) :=
  ⟨by rw [transverse,Measure.map_apply (remainder u).continuous.measurable MeasurableSet.univ]; simp⟩

theorem pair (hu : ‖u‖ = 1) :
    MeasurePreserving (fun z => (remainder u z,⟪u,z⟫)) (stdGaussian E)
      ((transverse u).prod normal) := by
  have hm := (remainder u).continuous.measurable
  have hp := unit_law hu
  exact ⟨hm.prodMk hp.measurable,((independent hu).map_prod_eq_prod_map_map
    hm.aemeasurable hp.measurable.aemeasurable).trans (by rw [hp.map_eq]; rfl)⟩

end RegularCapacity.HeatSpace
end
