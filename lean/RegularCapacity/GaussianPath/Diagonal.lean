import RegularCapacity.GaussianPath.Mesh
import RegularCapacity.GaussianPath.Reduction

/-!
# A diagonal criterion for the empirical extraction step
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

/-- P covers mesh oscillations; D covers the countable test equations
and cutoff errors whose failure probabilities vanish. -/
theorem Extract.of_mesh {P D : ℕ → ∀ i, Sample (X i) → Prop} {d : ℕ → ℝ}
    (hd : Summable d)
    (hp : ∀ k, ∀ᶠ i in atTop, risk (law (X i)) (P k i) ≤ d k)
    (he : ∀ k, Tendsto (fun i => risk (law (X i)) (D k i)) atTop (𝓝 0))
    (hc : ∀ ω : ∀ i, Sample (X i),
      (∀ᶠ k in atTop, ∀ᶠ i in atTop, P k i (ω i)) →
      (∀ k, ∀ᶠ i in atTop, D k i (ω i)) →
      Tendsto (fun i => bracket (V (X i) (ω i))/(X i).n) atTop (𝓝 0) →
      Tendsto (fun i => price (X i) (ω i)) atTop (𝓝 0) →
      ∃ r : ℕ → ℕ, Tendsto r atTop atTop ∧
        Extracted.{0,0,0,0,0,f} (fun i s => Y (X (r i)) s (ω (r i)))
          (fun i => (X (r i)).n) F Z a) :
    Extract X F Z a := by
  obtain ⟨E,_,hE,hP⟩ := mesh_events hd hp (ε := 1/4) (by norm_num)
  obtain ⟨G,hG,hD⟩ := diagonal_events he
  refine ⟨fun i => E i ∩ G i,1/2,by norm_num,?_,?_⟩
  · filter_upwards [hG.2.eventually_lt_const (show (0:ℝ) < 1/4 by norm_num)] with i hi
    have hu : E i ⊆ (E i ∩ G i) ∪ (G i)ᶜ := by
      intro w hw
      by_cases hg : w ∈ G i
      · exact Or.inl ⟨hw,hg⟩
      · exact Or.inr hg
    have hb := (hE i).trans ((measureReal_mono (μ := law (X i)) hu).trans
      (measureReal_union_le _ _))
    linarith
  · intro ω hw
    refine hc ω ?_ ?_
    · filter_upwards [hP] with k hk
      filter_upwards [hw,hk] with i hi h
      exact h _ hi.1
    · intro k
      filter_upwards [hw,hD k] with i hi h
      exact h _ hi.2

end RegularCapacity.GaussianPath
end
