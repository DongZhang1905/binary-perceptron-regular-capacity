import RegularCapacity.Positive.Attainment
import Mathlib.MeasureTheory.Constructions.KolmogorovExtension

/-!
# A concrete realization of Brownian observations from their finite laws
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Canonical

open MeasureTheory Filter Topology Set
open Columns Projection Remaining RegularCapacity.Positive ProbabilityTheory
open ProbabilityTheory.BrownianReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} {B : NNReal → Ω → ℝ}

abbrev Paths := NNReal → ℝ

def law : Measure Paths :=
  projectiveLimit projectiveFamily isProjectiveMeasureFamily_projectiveFamily

instance : IsProbabilityMeasure law :=
  isProbabilityMeasure_projectiveLimit isProjectiveMeasureFamily_projectiveFamily

def coord (t : NNReal) (w : Paths) := w t

theorem observations : IsPreBrownianReal coord law where
  hasLaw I := ⟨(Finset.measurable_restrict I).aemeasurable,
    isProjectiveLimit_projectiveLimit isProjectiveMeasureFamily_projectiveFamily I⟩

def past := generated coord (fun t => measurable_pi_apply t)

def Z := endpoint observations

def value := threshold past Z

theorem maximum : IsGreatest (loads past Z) value :=
  greatest observations (reveals_generated _ (fun t => measurable_pi_apply t)) (endpoint_ae observations)

theorem feasible_iff {a : ℝ} (ha : 0 < a) : TestR past Z a ↔ a ≤ value :=
  ⟨fun h => maximum.2 ⟨ha,h⟩,fun h => maximum.1.2.mono h⟩

theorem bounds : (1:ℝ)/64000 ≤ value ∧ value ≤ 2 := by
  refine ⟨maximum.2 ⟨seed_pos,Positive.feasible observations
    (reveals_generated _ (fun t => measurable_pi_apply t)) (endpoint_ae observations)⟩,?_⟩
  exact load_bound (standard observations (endpoint_ae observations)) maximum.1.1 maximum.1.2

end RegularCapacity.Canonical
end
