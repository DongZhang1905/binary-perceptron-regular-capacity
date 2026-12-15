import RegularCapacity.Canonical.Transfer
import RegularCapacity.Canonical.Observations

/-!
# Realization and version invariance of the remaining-variance optimum
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Canonical

open MeasureTheory Filter Topology Set
open Columns Projection Remaining RegularCapacity.Positive ProbabilityTheory
open ProbabilityTheory.BrownianReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} {B : NNReal → Ω → ℝ}

theorem process_map (H : IsPreBrownianReal B μ) (hm : ∀ t, Measurable (B t)) :
    MeasurePreserving (fun ω t => B t ω) μ law := by
  have hp : Measurable (fun ω t => B t ω) := Measurable.of_eval hm
  refine ⟨hp, IsProjectiveLimit.unique (α := fun _ : NNReal => ℝ) (P := projectiveFamily) ?_
    (isProjectiveLimit_projectiveLimit isProjectiveMeasureFamily_projectiveFamily)⟩
  intro I
  rw [Measure.map_map (Finset.measurable_restrict I) hp]
  exact (H.hasLaw I).map_eq

variable [IsProbabilityMeasure μ]

theorem natural_iff (H : IsPreBrownianReal B μ) {a : ℝ} (ha : 0 < a) :
    TestR (natural H) (endpoint H) a ↔ a ≤ value := by
  rw [← endpoint_eq H, test (sample_law H) (sigma H) Z ha,feasible_iff ha]

theorem same_value (H : IsPreBrownianReal B μ) :
    threshold (natural H) (endpoint H) = value := by
  have h := brownian_maximum H
  exact le_antisymm ((natural_iff H h.1.1).mp h.1.2)
    (h.2 ⟨maximum.1.1,(natural_iff H maximum.1.1).mpr le_rfl⟩)

theorem generated_loads (H : IsPreBrownianReal B μ) (hm : ∀ t, Measurable (B t))
    {X : Lp ℝ 2 μ} (hx : ⇑X =ᵐ[μ] B 1) :
    loads (generated B hm) X = loads past Z := by
  have hp := process_map H hm
  have hs (r : ℝ) : (generated B hm).sigma r =
      MeasurableSpace.comap (fun ω t => B t ω) (past.sigma r) := by
    simp only [past,generated,MeasurableSpace.comap_iSup,MeasurableSpace.comap_comp]
    rfl
  have he : observation hp Z = X := by
    exact Lp.ext ((Lp.coeFn_compMeasurePreserving Z hp).trans
      ((hp.quasiMeasurePreserving.ae_eq_comp (endpoint_ae observations)).trans hx.symm))
  rw [← he]
  ext a
  exact and_congr_right fun ha => test hp hs Z ha

theorem generated_value (H : IsPreBrownianReal B μ) (hm : ∀ t, Measurable (B t))
    {X : Lp ℝ 2 μ} (hx : ⇑X =ᵐ[μ] B 1) :
    threshold (generated B hm) X = value := by
  rw [threshold,generated_loads H hm hx]
  rfl

end RegularCapacity.Canonical
end
