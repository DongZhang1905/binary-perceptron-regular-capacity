import RegularCapacity.GaussianPath.Selection

/-!
# Selecting countably many meshes with summable nonvanishing failure bounds
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open Spectral Remaining
variable {Ω : ℕ → Type*} [∀ i, MeasurableSpace (Ω i)]
variable {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
variable {P : ℕ → ∀ i, Ω i → Prop} {d : ℕ → ℝ}

/-- The dimension at which a failure estimate starts may depend on
the mesh. No uniform convergence in the mesh index is needed. -/
theorem mesh_events (hd : Summable d)
    (h : ∀ k, ∀ᶠ i in atTop, risk (μ i) (P k i) ≤ d k) {ε : ℝ} (hε : 0 < ε) :
    ∃ (E : ∀ i, Set (Ω i)), (∀ i, MeasurableSet (E i)) ∧
      (∀ i, 1 - ε ≤ (μ i).real (E i)) ∧
      ∀ᶠ k in atTop, ∀ᶠ i in atTop, ∀ ω ∈ E i, P k i ω := by
  classical
  have hn (k) : 0 ≤ d k := by
    obtain ⟨i,hi⟩ := (h k).exists
    exact measureReal_nonneg.trans hi
  obtain ⟨K,hK⟩ := ((tendsto_sum_nat_add d).eventually_lt_const hε).exists
  let B (k i : ℕ) : Set (Ω i) :=
    if risk (μ i) (P k i) ≤ d k then {ω | ¬ P k i ω} else ∅
  have hb (k i) : μ i (B k i) ≤ ENNReal.ofReal (d k) := by
    apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (hn k)).mpr
    dsimp only [B]
    split
    · assumption
    · simpa using hn k
  let U (i : ℕ) := ⋃ j, B (j+K) i
  let E (i : ℕ) := (toMeasurable (μ i) (U i))ᶜ
  refine ⟨E,fun i => (measurableSet_toMeasurable _ _).compl,?_,?_⟩
  · intro i
    have hu : (μ i).real (U i) ≤ ε := by
      apply ENNReal.toReal_le_of_le_ofReal hε.le
      refine (measure_iUnion_le _).trans ((tsum_le_tsum (fun j => hb (j+K) i)).trans ?_)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => hn (j+K)) ((summable_nat_add_iff K).2 hd)]
      exact ENNReal.ofReal_le_ofReal hK.le
    dsimp only [E]
    rw [measureReal_compl (measurableSet_toMeasurable _ _),probReal_univ,
      measureReal_def,measure_toMeasurable]
    exact sub_le_sub_left hu _
  · filter_upwards [eventually_ge_atTop K] with k hk
    filter_upwards [h k] with i hi
    intro ω hw
    by_contra hf
    apply hw
    apply subset_toMeasurable
    apply mem_iUnion.mpr
    refine ⟨k-K,?_⟩
    rw [Nat.sub_add_cancel hk]
    simp [B,hi,hf]

end RegularCapacity.GaussianPath
end
