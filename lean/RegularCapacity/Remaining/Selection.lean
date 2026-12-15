import RegularCapacity.Spectral.Diagonal

/-!
# Selecting realizations with small endpoint errors

The dimension and probability space can vary. First form simultaneous
events for countably many accuracy levels, then choose one realization
at each dimension. No independence between the errors is used.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Remaining

open MeasureTheory Filter Topology Set
open Spectral

variable {Ω : ℕ → Type*} [∀ i, MeasurableSpace (Ω i)]
variable {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
variable {G H : ∀ i, Set (Ω i)} {f g : ∀ i, Ω i → ℝ}

def Small (μ : ∀ i, Measure (Ω i)) (f : ∀ i, Ω i → ℝ) : Prop :=
  ∀ ε > 0, Tendsto (fun i => risk (μ i) (fun ω => |f i ω| ≤ ε)) atTop (𝓝 0)

omit [∀ i, IsProbabilityMeasure (μ i)] in
theorem intersection (hG : HighProbability μ G) (hH : HighProbability μ H) :
    HighProbability μ (fun i => G i ∩ H i) := by
  refine ⟨fun i => (hG.1 i).inter (hH.1 i),?_⟩
  have ht := hG.2.add hH.2
  rw [add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => measureReal_nonneg) ?_
  intro i
  dsimp only
  rw [compl_inter]
  exact measureReal_union_le _ _

theorem select_points (hG : HighProbability μ G) :
    ∃ ω : ∀ i, Ω i, ∀ᶠ i in atTop, ω i ∈ G i := by
  classical
  have hn : ∀ i, Nonempty (Ω i) :=
    fun i => (nonempty_of_measure_ne_zero (μ := μ i) (s := univ)
      (by simp)).to_subtype
      |>.map Subtype.val
  have he : ∀ᶠ i in atTop, (G i).Nonempty := by
    filter_upwards [hG.2.eventually_lt_const zero_lt_one] with i hi
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,compl_empty] at hi
    simp [Measure.real] at hi
  refine ⟨fun i => if h : (G i).Nonempty then h.choose else Classical.choice (hn i),?_⟩
  filter_upwards [he] with i hi
  simpa [hi] using hi.choose_spec

omit [∀ i, IsProbabilityMeasure (μ i)] in
theorem Small.events (hf : Small μ f) :
    ∃ G, HighProbability μ G ∧ ∀ ω : ∀ i, Ω i, (∀ᶠ i in atTop, ω i ∈ G i) →
      Tendsto (fun i => f i (ω i)) atTop (𝓝 0) := by
  obtain ⟨G,hG,h⟩ := diagonal_events (P := fun k i ω => |f i ω| ≤ accuracy k)
    (fun k => hf _ (accuracy_pos k))
  refine ⟨G,hG,?_⟩
  intro ω hw
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨k,hk⟩ := (accuracy_zero.eventually_lt_const hε).exists
  filter_upwards [hw,h k] with i hi hh
  rw [Real.dist_eq,sub_zero]
  exact (hh _ hi).trans_lt hk

theorem choose_both (hG : HighProbability μ G) (hf : Small μ f) (hg : Small μ g) :
    ∃ ω : ∀ i, Ω i, (∀ᶠ i in atTop, ω i ∈ G i) ∧
      Tendsto (fun i => f i (ω i)) atTop (𝓝 0) ∧
      Tendsto (fun i => g i (ω i)) atTop (𝓝 0) := by
  obtain ⟨A,hA,ha⟩ := hf.events
  obtain ⟨B,hB,hb⟩ := hg.events
  obtain ⟨ω,hw⟩ := select_points (intersection hG (intersection hA hB))
  exact ⟨ω,hw.mono (fun _ h => h.1),ha _ (hw.mono fun _ h => h.2.1),
    hb _ (hw.mono fun _ h => h.2.2)⟩
end RegularCapacity.Remaining
end
