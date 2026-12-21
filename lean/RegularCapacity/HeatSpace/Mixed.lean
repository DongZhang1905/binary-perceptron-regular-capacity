import RegularCapacity.HeatSpace.Matrix

/-!
# Gaussian displacement times terminal output at positive scale
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.HeatSpace

open MeasureTheory Filter Topology Set
open ProbabilityTheory Obstruction Matrix
open scoped RealInnerProductSpace Real
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {n L c : ℝ} {F : Matrix ι κ ℝ → κ → ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {D : Ω → Matrix ι κ ℝ}

theorem mixed (ha : Gaussian.Entries μ D n) (hF : LipschitzOutput n L F)
    (hc : 0 < c) (X : Matrix ι κ ℝ) (j : κ) (i : ι × κ) :
    (∫ w, (c * (√n * D w i.1 i.2)) *
      raw n F (X + (c * √n) • D w) j ∂μ) = c ^ 2 * V n F c X j i := by
  let p := fun z : ι × κ → ℝ => (c * z i) * raw n F (X + c • unflatten z) j
  have hp : Continuous p := (continuous_const.mul (continuous_apply i)).mul
    ((raw_continuous hF j).comp (continuous_const.add ((continuous_const (y := c)).smul unflat_cont)))
  have h := (Gordon.pi_law ha.standard).integral_comp hp.aestronglyMeasurable
  have he := h.trans ((Gordon.pi_law (Gordon.coords (ι × κ))).integral_comp
    hp.aestronglyMeasurable).symm
  refine Eq.trans ?_ (he.trans ?_)
  · refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    dsimp only [Function.comp_apply,p]
    rw [mul_smul]
    rfl
  · rw [V,of_apply,← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    change (c * z i) * sample n F c X j z = c^2 * (z i / c * sample n F c X j z)
    field_simp

end RegularCapacity.HeatSpace
end
