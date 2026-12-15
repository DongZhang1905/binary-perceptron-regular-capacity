import RegularCapacity.Remaining.Test
import Mathlib.MeasureTheory.Function.FactorsThrough

/-!
# Exact factorization of the space of predictions under an observation map
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Canonical

open MeasureTheory Filter Topology Set
open Projection Remaining
variable {Ω Ξ : Type*} [m : MeasurableSpace Ω] [n : MeasurableSpace Ξ]
variable {μ : Measure Ω} {ν : Measure Ξ} {f : Ω → Ξ}
variable {F : Information Ω} {G : Information Ξ} {r : ℝ}

theorem observable (hf : MeasurePreserving f μ ν)
    (hs : F.sigma r = MeasurableSpace.comap f (G.sigma r))
    {X : Lp ℝ 2 ν} (hx : X ∈ (G.past ν).space r) :
    observation hf X ∈ (F.past μ).space r := by
  obtain ⟨g,hg,he⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp hx
  refine mem_lpMeas_iff_aestronglyMeasurable.mpr ⟨g ∘ f,?_,?_⟩
  · rw [hs]
    exact hg.comp_measurable (measurable_iff_comap_le.mpr le_rfl)
  exact (Lp.coeFn_compMeasurePreserving X hf).trans (hf.quasiMeasurePreserving.ae_eq_comp he)

theorem factor (hf : MeasurePreserving f μ ν)
    (hs : F.sigma r = MeasurableSpace.comap f (G.sigma r))
    {Y : Lp ℝ 2 μ} (hy : Y ∈ (F.past μ).space r) :
    ∃ X ∈ (G.past ν).space r, observation hf X = Y := by
  obtain ⟨g,hg,he⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp hy
  rw [hs] at hg
  obtain ⟨k,hk,rfl⟩ := StronglyMeasurable.exists_eq_measurable_comp (mY := G.sigma r) (f := f) hg
  have hi : MemLp k 2 ν := by
    rw [← hf.map_eq,memLp_map_measure_iff
      (hk.mono (G.le r)).aestronglyMeasurable hf.measurable.aemeasurable]
    exact (Lp.memLp Y).ae_eq he
  refine ⟨hi.toLp _, mem_lpMeas_iff_aestronglyMeasurable.mpr ⟨k,hk,hi.coeFn_toLp⟩,Lp.ext ?_⟩
  exact (Lp.coeFn_compMeasurePreserving _ hf).trans
    ((hf.quasiMeasurePreserving.ae_eq_comp hi.coeFn_toLp).trans he.symm)

end RegularCapacity.Canonical
end
