import RegularCapacity.Projection.Budget
import RegularCapacity.Endpoint.LiftLimit

/-!
# Passing from lifted row laws to the terminal inequalities

No convergence of the driving Brownian motions across the different
lifts is assumed. They determine measure-preserving maps into the
same terminal observation space.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Projection

open MeasureTheory Filter Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
variable {F : Information Ω} {Z : Lp ℝ 2 μ} {a A : ℝ} {tail : ℝ → ℝ}

theorem feasible_of_lifts
    {Ξ Λ : ℕ → Type*} [∀ i, MeasurableSpace (Ξ i)] [∀ i, MeasurableSpace (Λ i)]
    {ν : ∀ i, Measure (Ξ i)} {κ : ∀ i, Measure (Λ i)}
    [∀ i, IsProbabilityMeasure (ν i)] [∀ i, IsProbabilityMeasure (κ i)]
    {m : ℕ → Measure ℝ} [∀ i, IsFiniteMeasure (m i)]
    {Y U : ∀ i, Lp ℝ 2 (ν i)}
    {X W : ∀ i, Λ i → ℝ} {D : ℕ → ℝ} {C : ℝ}
    (ha : 0 < a) (h : ∀ i, Realization F Z a A tail (m i) (ν i) (Y i) (U i))
    (hD : Tendsto D atTop atTop)
    (hX : ∀ i, MemLp (X i) 2 (κ i)) (hW : ∀ i, MemLp (W i) 2 (κ i))
    (hp : ∀ i, 0 ≤ᵐ[κ i] X i)
    (hs : ∀ i, ProbabilityTheory.IdentDistrib (⇑(U i))
      (fun ω => Endpoint.wrap (D i) (W i ω)) (ν i) (κ i))
    (hl : ∀ i, ProbabilityTheory.IdentDistrib
      (fun ξ => Endpoint.wrap (D i) (Y i ξ))
      (fun ω => Endpoint.wrap (D i) (X i ω+W i ω)) (ν i) (κ i))
    (hb : ∀ᶠ i in atTop, ‖Y i‖^2 + 2*(∫ ω, X i ω^2 ∂κ i) ≤ C)
    (hz : Tendsto (fun i => ∫ ω, W i ω^2 ∂κ i) atTop (𝓝 0)) :
    Feasible F Z a A tail := by
  apply feasible_of_realizations ha h
  apply Endpoint.lifted_limit (C := C) hD hX (fun i => Lp.memLp (Y i)) hW hp hs hl _ hz
  simpa only [norm_sq] using hb

end RegularCapacity.Projection
end
