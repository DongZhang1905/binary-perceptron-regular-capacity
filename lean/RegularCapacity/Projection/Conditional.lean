import RegularCapacity.Projection.Deficit
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-!
# Conditional mean-square prediction error

The past is the actual subspace of square-integrable random variables
measurable with respect to a nested family of sigma algebras.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Projection

open MeasureTheory Filter Topology

variable {Ω : Type*} [m : MeasurableSpace Ω]
variable {μ : Measure Ω} [IsFiniteMeasure μ]

structure Information (Ω : Type*) [m : MeasurableSpace Ω] where
  sigma : ℝ → MeasurableSpace Ω
  mono : Monotone sigma
  le : ∀ r, sigma r ≤ m

namespace Information

variable (F : Information Ω)

def past (F : Information Ω) (μ : Measure Ω) : Past (Lp ℝ 2 μ) where
  space r := lpMeas ℝ ℝ (F.sigma r) 2 μ
  increasing := by
    intro r s hrs x hx
    exact mem_lpMeas_iff_aestronglyMeasurable.mpr
      ((mem_lpMeas_iff_aestronglyMeasurable.mp hx).mono (F.mono hrs))
  project := by
    intro r
    have : Fact (F.sigma r ≤ m) := ⟨F.le r⟩
    infer_instance

theorem prediction (r : ℝ) (D : Lp ℝ 2 μ) :
    ⇑((F.past μ).predict r D) =ᵐ[μ] μ[D | F.sigma r] := by
  have he := MemLp.condExpL2_ae_eq_condExp (𝕜 := ℝ) (F.le r) (Lp.memLp D)
  have ht : (Lp.memLp D).toLp _ = D := Lp.ext (Lp.memLp D).coeFn_toLp
  rw [ht] at he
  exact he

theorem residual_sq (r : ℝ) (D : Lp ℝ 2 μ) :
    ‖(F.past μ).residual r D‖^2 = ∫ ω, (D ω-(μ[D | F.sigma r]) ω)^2 ∂μ := by
  rw [norm_sq]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub D ((F.past μ).predict r D),F.prediction r D] with ω hs he
  simp only [Past.residual,hs,Pi.sub_apply,he]

theorem within_iff (D : Lp ℝ 2 μ) (a total : ℝ) (tail : ℝ → ℝ) :
    Within (F.past μ) a total tail D ↔
    a*(∫ ω, (D ω)^2 ∂μ) ≤ total ∧ ∀ r ∈ Set.Icc (0:ℝ) 1,
      a*(∫ ω, (D ω-(μ[D | F.sigma r]) ω)^2 ∂μ) ≤ tail r := by
  simp only [Within,F.residual_sq,norm_sq D]

end Information

end RegularCapacity.Projection
end
