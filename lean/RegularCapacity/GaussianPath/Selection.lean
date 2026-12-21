import RegularCapacity.Remaining.Selection

/-!
# Choosing realizations under a fixed positive probability bound
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open Spectral Remaining
variable {Ω : ℕ → Type*} [∀ i, MeasurableSpace (Ω i)]
variable {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
variable {G E : ∀ i, Set (Ω i)} {f : ∀ i, Ω i → ℝ}

theorem choose_positive {b : ℝ} (hb : 0 < b) (hE : ∀ᶠ i in atTop, b ≤ (μ i).real (E i))
    (hG : HighProbability μ G) :
    ∃ ω : ∀ i, Ω i, ∀ᶠ i in atTop, ω i ∈ G i ∩ E i := by
  classical
  obtain ⟨x,_⟩ := select_points hG
  have he : ∀ᶠ i in atTop, (G i ∩ E i).Nonempty := by
    filter_upwards [hE,hG.2.eventually_lt_const hb] with i hi hg
    by_contra h
    have hh : E i ⊆ (G i)ᶜ := fun w hw hw' => h ⟨w,hw',hw⟩
    exact (not_lt_of_ge (hi.trans (measureReal_mono hh))) hg
  refine ⟨fun i => if h : (G i ∩ E i).Nonempty then h.choose else x i,?_⟩
  filter_upwards [he] with i hi
  simpa [hi] using hi.choose_spec

theorem choose_cost {b : ℝ} (hb : 0 < b) (hE : ∀ᶠ i in atTop, b ≤ (μ i).real (E i))
    (hG : HighProbability μ G) (hf : Small μ f) :
    ∃ ω : ∀ i, Ω i, (∀ᶠ i in atTop, ω i ∈ G i ∩ E i) ∧
      Tendsto (fun i => f i (ω i)) atTop (𝓝 0) := by
  obtain ⟨H,hH,hf'⟩ := hf.events
  obtain ⟨ω,hw⟩ := choose_positive hb hE (intersection hG hH)
  exact ⟨ω,hw.mono fun _ h => ⟨h.1.1,h.2⟩,hf' ω (hw.mono fun _ h => h.1.2)⟩

end RegularCapacity.GaussianPath
end
