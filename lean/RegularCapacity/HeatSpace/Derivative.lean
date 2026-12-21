import RegularCapacity.HeatSpace.Line

/-!
# A directional derivative formula for bounded continuous Gaussian data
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

theorem translate (hp : Continuous p) (hb : ∀ z, ‖p z‖ ≤ 1) (hu : ‖u‖ = 1) (t : ℝ) :
    (∫ z, value u p t z ∂transverse u) = ∫ z, p (z+t • u) ∂stdGaussian E := by
  refine Eq.trans (integral_prod _ (v_int hp hb u t)).symm ?_
  rw [← Polarization.pull (pair hu) (v_int hp hb u t).aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only [line]
  rw [rest,add_smul]
  congr 1
  abel

theorem identity (hp : Continuous p) (hb : ∀ z, ‖p z‖ ≤ 1) (hu : ‖u‖ = 1) :
    (∫ z, change u p 0 z ∂transverse u) = ∫ z, ⟪u,z⟫ * p z ∂stdGaussian E := by
  refine Eq.trans (integral_prod _ (c_int hp hb u 0)).symm ?_
  rw [← Polarization.pull (pair hu) (c_int hp hb u 0).aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [line,zero_add,rest,sub_add_cancel]

theorem unit (hp : Continuous p) (hb : ∀ z, ‖p z‖ ≤ 1) (hu : ‖u‖ = 1) :
    HasDerivAt (fun t : ℝ => ∫ z, p (z+t • u) ∂stdGaussian E)
      (∫ z, ⟪u,z⟫ * p z ∂stdGaussian E) 0 := by
  have h := mean_deriv hp hb u
  simp only [translate hp hb hu,identity hp hb hu] at h
  exact h

theorem directional (hp : Continuous p) (hb : ∀ z, ‖p z‖ ≤ 1) (v : E) :
    HasDerivAt (fun t : ℝ => ∫ z, p (z+t • v) ∂stdGaussian E)
      (∫ z, ⟪v,z⟫ * p z ∂stdGaussian E) 0 := by
  by_cases hv : v = 0
  · subst v
    simp only [smul_zero,add_zero,inner_zero_left,zero_mul,integral_zero]
    exact hasDerivAt_const _ _
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := norm_smul_inv_norm hv
  have he : ‖v‖ • u = v := smul_inv_smul₀ (norm_ne_zero_iff.mpr hv) v
  have h := unit hp hb hu
  have hz : 0 * ‖v‖ = 0 := zero_mul _
  rw [← hz] at h
  have hh := h.comp (0:ℝ) ((hasDerivAt_id' (0:ℝ)).mul_const ‖v‖)
  have hm : (∫ z, ⟪v,z⟫ * p z ∂stdGaussian E) =
      ‖v‖ * (∫ z, ⟪u,z⟫ * p z ∂stdGaussian E) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [← mul_assoc,← real_inner_smul_left,he]
  rw [hm,mul_comm]
  simpa only [Function.comp_def,mul_smul,he,one_mul] using hh

end RegularCapacity.HeatSpace
end
