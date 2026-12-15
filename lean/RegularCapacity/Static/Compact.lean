import RegularCapacity.Static.Family

/-!
# Weak compactness with an unbounded but fixed Gaussian marginal
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Static

open MeasureTheory Filter Topology Set
open Columns
open Smoothing (normal)
variable {M N : Columns.Law} {a b t : ℝ}

def retract (p : Triple) : Triple := (p.1,cut (-1) 1 p.2)

theorem retract_cont : Continuous retract :=
  continuous_fst.prodMk ((cut_cont _ _).comp continuous_snd)

theorem retract_iff (ν : ProbabilityMeasure Triple) :
    (∀ᵐ p ∂(ν : Measure Triple), p.2 ∈ Box) ↔ ν.map retract = ν := by
  constructor
  · intro h
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    refine (Measure.map_congr ?_).trans Measure.map_id
    filter_upwards [h] with p hp
    simp only [retract,cut_eq hp,id_eq]
  intro h
  have he : (ν : Measure Triple).map retract = ν := by
    rw [← ProbabilityMeasure.toMeasure_map,h]
  rw [← he]
  exact (ae_map_iff retract_cont.measurable.aemeasurable
    (measurable_snd measurableSet_Icc)).2 (Eventually.of_forall fun p =>
      cut_range (by norm_num) p.2)

theorem closed (M : Columns.Law) : IsClosed (family M) := by
  let ν : ProbabilityMeasure Pair := ⟨input M,inferInstance⟩
  have he : family M = {q | ProbabilityMeasure.map q Prod.fst = ν} ∩
      {q | ProbabilityMeasure.map q retract = q} := by
    ext q
    simp only [family,mem_ofPred_eq,mem_inter_iff,retract_iff]
    apply and_congr_left'
    rw [← ProbabilityMeasure.toMeasure_injective.eq_iff,ProbabilityMeasure.toMeasure_map]
    rfl
  rw [he]
  exact (isClosed_eq (ProbabilityMeasure.continuous_map continuous_fst) continuous_const).inter
    (isClosed_eq (ProbabilityMeasure.continuous_map retract_cont) continuous_id)

theorem tight (M : Columns.Law) :
    IsTightMeasureSet {ν | ∃ q ∈ family M, (q : Measure Triple) = ν} := by
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2
  intro ε hε
  obtain ⟨K,hk,h⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
    (isTightMeasureSet_singleton (μ := input M)) ε hε
  refine ⟨K ×ˢ Box,hk.prod isCompact_Icc,?_⟩
  rintro _ ⟨q,⟨hq,hs⟩,rfl⟩
  refine le_trans ?_ (h _ (mem_singleton _))
  rw [← hq,Measure.map_apply measurable_fst hk.measurableSet.compl]
  apply measure_mono_ae
  filter_upwards [hs] with p hp hc
  exact fun h' => hc ⟨h',hp⟩

instance (M : Columns.Law) : CompactSpace (Plan M) :=
  isCompact_iff_compactSpace.1
    ((isCompact_closure_of_isTightMeasureSet (S := family M) (tight M)).of_isClosed_subset
      (closed M) subset_closure)

end RegularCapacity.Static
end
