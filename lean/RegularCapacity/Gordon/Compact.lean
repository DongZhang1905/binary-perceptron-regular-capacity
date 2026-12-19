import RegularCapacity.Gordon.Finite
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Maps.Proper.Basic

/-!
# From finite comparisons to a compact minimizing variable by two finite subcovers
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Gordon

open MeasureTheory Filter Topology Set
open ProbabilityTheory
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem open_bound {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] [μ.Regular] {S : Set Ω} (hs : IsOpen S) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ K ⊆ S, IsCompact K → μ.real K ≤ c) : μ.real S ≤ c := by
  by_contra! hl
  obtain ⟨K,hk,hi,ht⟩ := hs.exists_lt_isCompact
    ((ENNReal.ofReal_lt_iff_lt_toReal hc (measure_ne_top μ S)).mpr hl)
  exact ((ENNReal.ofReal_lt_iff_lt_toReal hc (measure_ne_top μ K)).mp ht).not_ge (h K hk hi)

theorem rows {I J : Type*} [Fintype J] {P A : I → J → E} (h : Ordered P A)
    (b : I → J → ℝ) :
    (stdGaussian E).real (bad fun z i j => ⟪P i j,z⟫ + b i j) ≤
      (stdGaussian E).real (bad fun z i j => ⟪A i j,z⟫ + b i j) := by
  let U (i : I) := {z | ∀ j, ⟪P i j,z⟫ + b i j < 0}
  have ho (i : I) : IsOpen (U i) := by
    simp only [U,ofPred_forall]
    exact isOpen_iInter_of_finite fun j =>
      isOpen_lt ((continuous_const.inner continuous_id).add continuous_const) continuous_const
  refine open_bound (bad_open (fun i j =>
    (continuous_const.inner continuous_id).add continuous_const)) measureReal_nonneg ?_
  intro K hk hi
  obtain ⟨s,hs⟩ := hi.elim_finite_subcover U ho (fun z hz => mem_iUnion.mpr (hk hz))
  have h' : Ordered (fun i : s => P i) (fun i : s => A i) :=
    ⟨fun i j k l => h.orth i j k l,fun i j k l => h.cross i j k l,
      fun i j l => h.same i j l⟩
  refine le_trans (measureReal_mono ?_) ((finite h' fun i => b i).trans (measureReal_mono ?_))
  · intro z hz
    obtain ⟨i,hi,hu⟩ := mem_iUnion₂.mp (hs hz)
    exact ⟨⟨i,hi⟩,hu⟩
  rintro z ⟨i,hi⟩
  exact ⟨i,hi⟩

def weak {Ω V W : Type*} (X : Ω → V → W → ℝ) := {z | ∃ i, ∀ j, X z i j ≤ 0}

variable {Ω V W : Type*} [TopologicalSpace Ω] [TopologicalSpace V] [CompactSpace V]
  {X : Ω → V → W → ℝ}

theorem weak_closed (hx : ∀ j, Continuous (fun p : Ω × V => X p.1 p.2 j)) :
    IsClosed (weak X) := by
  have he : weak X = Prod.fst '' {p : Ω × V | ∀ j, X p.1 p.2 j ≤ 0} := by
    ext z
    exact ⟨fun ⟨v,hv⟩ => ⟨(z,v),hv,rfl⟩,fun ⟨⟨x,v⟩,hv,he⟩ => he ▸ ⟨v,hv⟩⟩
  rw [he,ofPred_forall]
  exact isClosedMap_fst_of_compactSpace _ (isClosed_iInter fun j =>
    isClosed_le (hx j) continuous_const)

variable [T2Space Ω] [MeasurableSpace Ω] [BorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [μ.Regular]

theorem columns (hx : ∀ j, Continuous (fun p : Ω × V => X p.1 p.2 j)) {c : ℝ}
    (h : ∀ s : Finset W, c ≤ μ.real (bad fun z i (j : s) => X z i j)) :
    c ≤ μ.real (weak X) := by
  have hc : c ≤ 1 := (h ∅).trans ((measureReal_mono (subset_univ _)).trans_eq probReal_univ)
  have hm := (weak_closed hx).measurableSet
  suffices μ.real (weak X)ᶜ ≤ 1 - c by
    rw [measureReal_compl hm,probReal_univ] at this
    exact (sub_le_sub_iff_left _).mp this
  refine open_bound (weak_closed hx).isOpen_compl (sub_nonneg.mpr hc) ?_
  intro K hk hi
  let U (j : W) := {p : Ω × V | 0 < X p.1 p.2 j}
  have ho (j : W) : IsOpen (U j) := isOpen_lt continuous_const (hx j)
  have hd : K ×ˢ (univ : Set V) ⊆ ⋃ j, U j := by
    rintro ⟨z,i⟩ hz
    by_contra he
    exact hk hz.1 ⟨i,fun j => le_of_not_gt fun hj => he (mem_iUnion.mpr ⟨j,hj⟩)⟩
  obtain ⟨s,hs⟩ := (hi.prod isCompact_univ).elim_finite_subcover U ho hd
  have ht : bad (fun z i (j : s) => X z i j) ⊆ Kᶜ := by
    rintro z ⟨i,hi⟩ hz
    obtain ⟨j,hj,hu⟩ := mem_iUnion₂.mp (hs (show (z,i) ∈ K ×ˢ (univ : Set V)
      from ⟨hz,mem_univ _⟩))
    exact (hi ⟨j,hj⟩).not_ge (le_of_lt hu)
  have he := (h s).trans (measureReal_mono ht)
  rw [measureReal_compl hi.measurableSet,probReal_univ] at he
  exact (le_sub_comm).mp he

end RegularCapacity.Gordon
end
