import RegularCapacity.Projection.Link
import RegularCapacity.Projection.Lifts

/-!
# Terminal inequalities from identified rates and smoothed marginals

The input for each radius is a row process with the convolved laws,
a measure-preserving observation and the stochastic test identities.
The budget inequality comes from the limiting rate tests. It is not
a hypothesis on the projected terminal variable.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Projection

open MeasureTheory Filter Topology

open Endpoint

variable {m : Measure ℝ} [IsFiniteMeasure m] [NullSingletonClass m]
variable {a : ℝ} {h : ℝ → ℝ} {L : Link m a h}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
variable {F : Information Ω} {Z : Lp ℝ 2 μ}
variable {Ξ J : Type*} [MeasurableSpace Ξ] [MeasurableSpace J]
variable {ν : Measure Ξ} [IsFiniteMeasure ν] {κ : Measure J} [IsFiniteMeasure κ]
variable {K : ℝ → J → ℝ} {Y U : Lp ℝ 2 ν}

structure RowProcess (L : Link m a h) (F : Information Ω) (Z : Lp ℝ 2 μ)
    (κ : Measure J) (K : ℝ → J → ℝ) (Y U : Lp ℝ 2 ν) where
  f : Ξ → Ω
  preserves : MeasurePreserving f ν μ
  b : ℝ → Lp ℝ 2 ν
  v : ℝ → Lp ℝ 2 ν
  marginals : Marginals L κ K b v
  representation : Representation L.C (F.past μ) (observation preserves)
    (Y-U) (unit ν) Z b (response L.C v)

def RowProcess.realize (H : RowProcess L F Z κ K Y U) (hj : L.Joint) :
    Realization F Z a (capacityAt h 0) (capacityAt h) m ν Y U where
  C := L.C
  f := H.f
  preserves := H.preserves
  b := H.b
  v := H.v
  representation := H.representation
  flat := H.marginals.flat
  zero := H.marginals.zero
  measurable := H.marginals.measurable
  w := L.w
  integrable := L.reveal.pullback L.integrable
  charge := H.marginals.charged hj
  total := (L.reveal.bound L.integrable (fun _ => sq_nonneg _)).1
  remaining := (L.reveal.bound L.integrable (fun _ => sq_nonneg _)).2

theorem terminal_from_rates
    {Ξ Λ : ℕ → Type*} [∀ i, MeasurableSpace (Ξ i)] [∀ i, MeasurableSpace (Λ i)]
    {ν : ∀ i, Measure (Ξ i)} {ω : ∀ i, Measure (Λ i)}
    [∀ i, IsProbabilityMeasure (ν i)] [∀ i, IsProbabilityMeasure (ω i)]
    {κ : ℕ → Measure J} [∀ i, IsFiniteMeasure (κ i)] {K : ℕ → ℝ → J → ℝ}
    {Y U : ∀ i, Lp ℝ 2 (ν i)} {X W : ∀ i, Λ i → ℝ} {D : ℕ → ℝ} {C : ℝ}
    (ha : 0 < a) (hj : L.Joint)
    (H : ∀ i, RowProcess L F Z (κ i) (K i) (Y i) (U i))
    (hD : Tendsto D atTop atTop)
    (hX : ∀ i, MemLp (X i) 2 (ω i)) (hW : ∀ i, MemLp (W i) 2 (ω i))
    (hp : ∀ i, 0 ≤ᵐ[ω i] X i)
    (hs : ∀ i, ProbabilityTheory.IdentDistrib (⇑(U i))
      (fun ξ => wrap (D i) (W i ξ)) (ν i) (ω i))
    (hl : ∀ i, ProbabilityTheory.IdentDistrib
      (fun ξ => wrap (D i) (Y i ξ))
      (fun ξ => wrap (D i) (X i ξ+W i ξ)) (ν i) (ω i))
    (hb : ∀ᶠ i in atTop, ‖Y i‖^2 + 2*(∫ ξ, X i ξ^2 ∂ω i) ≤ C)
    (hz : Tendsto (fun i => ∫ ξ, W i ξ^2 ∂ω i) atTop (𝓝 0)) :
    Feasible F Z a (capacityAt h 0) (capacityAt h) :=
  feasible_of_lifts ha (fun i => (H i).realize hj) hD hX hW hp hs hl hb hz
end RegularCapacity.Projection
end
