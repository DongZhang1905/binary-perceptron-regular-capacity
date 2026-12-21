import RegularCapacity.GaussianPath.Limits
import RegularCapacity.GaussianPath.Diagonal

/-!
# Applying the extraction criterion using the physical terminal conditions
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open ProbabilityTheory Obstruction Matrix Spectral Remaining Projection
open scoped Real
universe u v f
variable {S : Type f} [MeasurableSpace S] {μ₀ : Measure S}
variable {F : Information S} {Z : Lp ℝ 2 μ₀} {a : ℝ}
variable {X : ℕ → Experiment.{u}}

theorem terminal_events (ha : 0 < a) (hr : Regime Gaussian.design a X)
    (hc : Small (fun i => (X i).μ) (fun i => (X i).clippedCost)) :
    ∃ G, HighProbability (fun i => law (X i)) G ∧
    ∀ ω : ∀ i, Sample (X i), (∀ᶠ i in atTop, ω i ∈ G i) →
      Tendsto (fun i => square (X i) (ω i)) atTop (𝓝 1) ∧
      Tendsto (fun i => deficit (X i) (ω i)) atTop (𝓝 0) := by
  have hp : Small (fun i => law (X i)) (fun i => price (X i)) :=
    cost_small (fun i => endpoint _ (hr.mem i)) hc
  obtain ⟨E,hE,hp'⟩ := hp.events
  obtain ⟨K,hk,G,hG,hb⟩ := cap_events hr
  refine ⟨_,intersection hE hG,fun ω hw => ?_⟩
  have ht := hp' ω (hw.mono fun _ h => h.1)
  exact ⟨square_one ω ht,deficit_zero ha hr ω hk
    ((hw.and hb).mono fun _ h => h.2 _ h.1.2) ht⟩

theorem Extract.of_outputs (ha : 0 < a) (hr : Regime Gaussian.design a X)
    (hc : Small (fun i => (X i).μ) (fun i => (X i).clippedCost))
    {P D : ℕ → ∀ i, Sample (X i) → Prop} {d : ℕ → ℝ}
    (hd : Summable d)
    (hp : ∀ k, ∀ᶠ i in atTop, risk (law (X i)) (P k i) ≤ d k)
    (he : ∀ k, Tendsto (fun i => risk (law (X i)) (D k i)) atTop (𝓝 0))
    (hlim : ∀ ω : ∀ i, Sample (X i),
      (∀ᶠ k in atTop, ∀ᶠ i in atTop, P k i (ω i)) →
      (∀ k, ∀ᶠ i in atTop, D k i (ω i)) →
      Tendsto (fun i => bracket (V (X i) (ω i))/(X i).n) atTop (𝓝 0) →
      Tendsto (fun i => square (X i) (ω i)) atTop (𝓝 1) →
      Tendsto (fun i => deficit (X i) (ω i)) atTop (𝓝 0) →
      ∃ r : ℕ → ℕ, Tendsto r atTop atTop ∧
        Extracted.{0,0,0,0,0,f} (fun i s => Y (X (r i)) s (ω (r i)))
          (fun i => (X (r i)).n) F Z a) :
    Extract X F Z a := by
  obtain ⟨G,hG,ht⟩ := terminal_events ha hr hc
  refine Extract.of_mesh (D := fun k i w => D k i w ∧ w ∈ G i) hd hp ?_ ?_
  · intro k
    have hh := (he k).add hG.2
    rw [add_zero] at hh
    exact squeeze_zero (fun _ => risk_nonneg)
      (fun i => risk_and (le_refl _) (le_refl _)) hh
  · intro ω hω hw hb _
    obtain ⟨hs,hd'⟩ := ht ω ((hw 0).mono fun _ h => h.2)
    exact hlim ω hω (fun k => (hw k).mono fun _ h => h.1) hb hs hd'

end RegularCapacity.GaussianPath
end
