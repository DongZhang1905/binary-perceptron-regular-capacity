import RegularCapacity.Spectral.Risk
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# A single measurable sequence of events

The sample space may change with dimension. Even when the simultaneous
predicates are indexed by arbitrary sets, measurable envelopes of their
failures give measurable good events with the same outer error bounds.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Spectral

open MeasureTheory Filter Topology

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
variable {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
variable {P : ℕ → ∀ n, Ω n → Prop}

def accuracy (k : ℕ) : ℝ := 1/((k:ℝ)+1)

theorem accuracy_pos (k : ℕ) : 0 < accuracy k := by unfold accuracy; positivity

theorem accuracy_zero : Tendsto accuracy atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

def HighProbability (μ : ∀ n, Measure (Ω n)) (G : ∀ n, Set (Ω n)) : Prop :=
  (∀ n, MeasurableSet (G n)) ∧ Tendsto (fun n => (μ n).real (G n)ᶜ) atTop (𝓝 0)

omit [∀ n, IsProbabilityMeasure (μ n)] in
theorem diagonal_events
    (h : ∀ i, Tendsto (fun n => risk (μ n) (P i n)) atTop (𝓝 0)) :
    ∃ G, HighProbability μ G ∧ ∀ i, ∀ᶠ n in atTop, ∀ ω ∈ G n, P i n ω := by
  classical
  let partialRisk := fun k n => ∑ i ∈ Finset.range k, risk (μ n) (P i n)
  let S := fun n => (Finset.range (n+1)).filter (fun k => partialRisk k n ≤ accuracy k)
  have hS (n) : (S n).Nonempty := by
    refine ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ n),?_⟩⟩
    simpa [partialRisk] using (accuracy_pos 0).le
  let k := fun n => (S n).max' (hS n)
  have hk : ∀ n, partialRisk (k n) n ≤ accuracy (k n) := fun n =>
    (Finset.mem_filter.mp ((S n).max'_mem (hS n))).2
  have ht : Tendsto k atTop atTop := by
    apply tendsto_atTop.mpr
    intro m
    have hm : Tendsto (partialRisk m) atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using tendsto_finsetSum
        (f := fun i n => risk (μ n) (P i n)) (a := fun _ => (0 : ℝ))
        (Finset.range m) (fun i _ => h i)
    filter_upwards [eventually_ge_atTop m,hm.eventually_lt_const (accuracy_pos m)]
      with n hn he
    exact Finset.le_max' (S n) m (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hn),he.le⟩)
  let F := fun n => ⋃ i ∈ Finset.range (k n), {ω | ¬ P i n ω}
  let G := fun n => (toMeasurable (μ n) (F n))ᶜ
  refine ⟨G,⟨fun n => (measurableSet_toMeasurable _ _).compl,?_⟩,?_⟩
  · apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) _
      (accuracy_zero.comp ht)
    apply Eventually.of_forall
    intro n
    change (μ n).real ((toMeasurable (μ n) (F n))ᶜ)ᶜ ≤ accuracy (k n)
    rw [compl_compl,measureReal_def,measure_toMeasurable]
    exact (measureReal_biUnion_finset_le (μ := μ n) (Finset.range (k n))
      (fun i => {ω | ¬ P i n ω})).trans (hk n)
  · intro i
    filter_upwards [ht.eventually (eventually_gt_atTop i)] with n hn
    intro ω hω
    by_contra hbad
    exact hω (subset_toMeasurable (μ n) (F n)
      (Set.mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr hn,hbad⟩))

theorem HighProbability.probability {G : ∀ n, Set (Ω n)} (h : HighProbability μ G) :
    Tendsto (fun n => (μ n).real (G n)) atTop (𝓝 1) := by
  have ht : Tendsto (fun n => 1-(μ n).real (G n)ᶜ) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub h.2
  apply ht.congr'
  apply Eventually.of_forall
  intro n
  simp only [measureReal_compl (h.1 n),probReal_univ,sub_sub_cancel]

end RegularCapacity.Spectral
end
