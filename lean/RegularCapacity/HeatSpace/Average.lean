import RegularCapacity.Gordon.Laws
import RegularCapacity.Obstruction.Averaging
import RegularCapacity.Obstruction.Derivative
import RegularCapacity.HeatSpace.Derivative

/-!
# Passing from a normalized design to standard Gaussian coordinates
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

abbrev Space (ι κ : Type*) := EuclideanSpace ℝ (ι × κ)

def sample (n : ℝ) (F : Matrix ι κ ℝ → κ → ℝ) (c : ℝ) (X : Matrix ι κ ℝ) (j : κ)
    (z : Space ι κ) := raw n F (X + c • unflatten z.ofLp) j

omit [Fintype ι] [Fintype κ] in
theorem unflat_cont : Continuous (unflatten (ι := ι) (κ := κ)) :=
  continuous_matrix fun i j => continuous_apply (i,j)

theorem sample_cont (hF : LipschitzOutput n L F) (c : ℝ) (X : Matrix ι κ ℝ) (j : κ) :
    Continuous (sample n F c X j) :=
  (raw_continuous hF j).comp (continuous_const.add ((continuous_const (y := c)).smul
    (unflat_cont.comp (PiLp.continuous_ofLp 2 _))))

omit [Fintype ι] [Fintype κ] in
theorem sample_bound (n : ℝ) (F : Matrix ι κ ℝ → κ → ℝ) (c : ℝ)
    (X : Matrix ι κ ℝ) (j : κ) (z : Space ι κ) : ‖sample n F c X j z‖ ≤ 1 := by
  rw [Real.norm_eq_abs]
  exact cube _ _

theorem mean (ha : Gaussian.Entries μ D n) (hF : LipschitzOutput n L F)
    (c : ℝ) (X : Matrix ι κ ℝ) (j : κ) :
    average μ (fun ω => (c * √n) • D ω) n F X j =
      ∫ z, sample n F c X j z ∂stdGaussian (Space ι κ) := by
  let p := fun z : ι × κ → ℝ => raw n F (X + c • unflatten z) j
  have hp : Continuous p :=
    (raw_continuous hF j).comp (continuous_const.add ((continuous_const (y := c)).smul unflat_cont))
  have h := (Gordon.pi_law ha.standard).integral_comp hp.aestronglyMeasurable
  refine Eq.trans ?_ (h.trans ((Gordon.pi_law (Gordon.coords (ι × κ))).integral_comp
    hp.aestronglyMeasurable).symm)
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  dsimp only [Function.comp_apply,p]
  rw [mul_smul]
  rfl

end RegularCapacity.HeatSpace
end
