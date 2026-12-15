import RegularCapacity.Remaining.Completion
import RegularCapacity.Projection.Process

/-!
# Recovering the remaining-variance test from a family of lifts

The smoothing radius may change the realization space. Only the
observation space, deterministic limit and terminal target are common.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Remaining

open MeasureTheory Filter Topology Set
open Projection Columns
open Endpoint ProbabilityTheory
universe u v w

variable {m : Measure ℝ} [IsFiniteMeasure m] [NullSingletonClass m] {a : ℝ}
variable {Ω : Type w} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
variable {F : Information Ω} {Z : Lp ℝ 2 μ} {D : Limit m a}

structure Lifts (D : Limit m a) (F : Information Ω) (Z : Lp ℝ 2 μ) where
  Ξ : ℕ → Type u
  Λ : ℕ → Type v
  [row_space : ∀ i, MeasurableSpace (Ξ i)]
  [endpoint_space : ∀ i, MeasurableSpace (Λ i)]
  ν : ∀ i, Measure (Ξ i)
  ω : ∀ i, Measure (Λ i)
  [row_prob : ∀ i, IsProbabilityMeasure (ν i)]
  [endpoint_prob : ∀ i, IsProbabilityMeasure (ω i)]
  κ : ℕ → Measure ℝ
  [finite : ∀ i, IsFiniteMeasure (κ i)]
  K : ℕ → ℝ → ℝ → ℝ
  Y : ∀ i, Lp ℝ 2 (ν i)
  U : ∀ i, Lp ℝ 2 (ν i)
  X : ∀ i, Λ i → ℝ
  W : ∀ i, Λ i → ℝ
  radius : ℕ → ℝ
  C : ℝ
  row : ∀ i, RowProcess D.link F Z (κ i) (K i) (Y i) (U i)
  large : Tendsto radius atTop atTop
  endpoint : ∀ i, MemLp (X i) 2 (ω i)
  noise : ∀ i, MemLp (W i) 2 (ω i)
  sign : ∀ i, 0 ≤ᵐ[ω i] X i
  start : ∀ i, IdentDistrib (⇑(U i)) (fun ξ => wrap (radius i) (W i ξ)) (ν i) (ω i)
  finish : ∀ i, IdentDistrib (fun ξ => wrap (radius i) (Y i ξ))
    (fun ξ => wrap (radius i) (X i ξ+W i ξ)) (ν i) (ω i)
  bound : ∀ᶠ i in atTop, ‖Y i‖^2 + 2*(∫ ξ, X i ξ^2 ∂ω i) ≤ C
  small : Tendsto (fun i => ∫ ξ, W i ξ^2 ∂ω i) atTop (𝓝 0)

theorem Lifts.recovers (H : Lifts D F Z) (ha : 0 < a) (hj : D.link.Joint) :
    TestR F Z a := by
  let _ := H.row_space
  let _ := H.endpoint_space
  let _ := H.row_prob
  let _ := H.endpoint_prob
  let _ := H.finite
  exact ⟨D.path,D.full,terminal_from_rates ha hj H.row H.large H.endpoint H.noise
    H.sign H.start H.finish H.bound H.small⟩
end RegularCapacity.Remaining
end
