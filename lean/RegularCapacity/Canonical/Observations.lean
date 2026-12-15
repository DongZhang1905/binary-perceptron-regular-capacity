import RegularCapacity.Canonical.Paths

/-!
# The measurable process map and its pullback filtration
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Canonical

open MeasureTheory Filter Topology Set
open Columns Projection Remaining RegularCapacity.Positive ProbabilityTheory
open ProbabilityTheory.BrownianReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} {B : NNReal → Ω → ℝ}

def sample (H : IsPreBrownianReal B μ) (ω : Ω) : Paths :=
  fun t => (H.aemeasurable t).mk (B t) ω

theorem sample_measurable (H : IsPreBrownianReal B μ) : Measurable (sample H) :=
  Measurable.of_eval fun t => (H.aemeasurable t).measurable_mk

theorem sample_law (H : IsPreBrownianReal B μ) : MeasurePreserving (sample H) μ law := by
  refine ⟨sample_measurable H, IsProjectiveLimit.unique (α := fun _ : NNReal => ℝ) (P := projectiveFamily) ?_
    (isProjectiveLimit_projectiveLimit isProjectiveMeasureFamily_projectiveFamily)⟩
  intro I
  rw [Measure.map_map (Finset.measurable_restrict I) (sample_measurable H)]
  exact ((H.congr (fun t => (H.aemeasurable t).ae_eq_mk)).hasLaw I).map_eq

theorem sigma (H : IsPreBrownianReal B μ) (r : ℝ) :
    (natural H).sigma r = MeasurableSpace.comap (sample H) (past.sigma r) := by
  simp only [past,natural,generated,MeasurableSpace.comap_iSup,MeasurableSpace.comap_comp]
  rfl

theorem endpoint_eq (H : IsPreBrownianReal B μ) :
    observation (sample_law H) Z = endpoint H := by
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving Z (sample_law H)).trans ?_
  refine ((sample_law H).quasiMeasurePreserving.ae_eq_comp (endpoint_ae observations)).trans ?_
  exact ((H.aemeasurable 1).ae_eq_mk.symm).trans (endpoint_ae H).symm

end RegularCapacity.Canonical
end
