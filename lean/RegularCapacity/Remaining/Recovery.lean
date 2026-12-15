import RegularCapacity.Remaining.LiftFamily
import RegularCapacity.Endpoint.RateEvents

/-!
# From identified subsequential data to the remaining-variance test

The finite-dimensional common event is selected before the sample
points, subsequence, limiting clocks and smoothed realizations. The
extraction premise only calls for convergence of the three functionals
and data for the row and column constructions. It contains no joint
budget inequality or terminal correction.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Remaining

open MeasureTheory Filter Topology Set
open Projection Columns
open Spectral Endpoint
universe u v w o b x y f
variable {S : Type f} [MeasurableSpace S] {μ₀ : Measure S} [IsFiniteMeasure μ₀]
variable {F : Information S} {Z : Lp ℝ 2 μ₀} {a : ℝ}
variable {I : ℕ → Type u} {J : ℕ → Type v} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
variable [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (J i)]
variable {n : ℕ → ℝ} {M : ℝ}


def Extracted (Y : ∀ i, ℝ → Matrix (I i) (J i) ℝ) (n : ℕ → ℝ)
    (F : Information S) (Z : Lp ℝ 2 μ₀) (a : ℝ) : Prop :=
  ∃ (m : Measure ℝ) (_ : IsFiniteMeasure m) (_ : NullSingletonClass m) (D : Limit m a),
    Nonempty (Lifts.{x,y,f} D F Z) ∧
    ∀ c > 0, Identifies.{u,v,w} Y n (m.restrict {t | c ≤ D.C.p t}) D.R

variable {Ω : ℕ → Type o} {Ξ : ℕ → Type b}
variable [∀ i, MeasurableSpace (Ω i)] [∀ i, MeasurableSpace (Ξ i)]
variable {μ : ∀ i, Measure (Ω i)} {ν : ∀ i, Measure (Ξ i)}
variable [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
variable {g : ∀ i, Ξ i → I i → ℝ} {h : ∀ i, Ξ i → J i → ℝ}
variable {q : ℝ → ℝ → ℝ → ℝ} {z : ℝ → ℝ}

theorem recovery_events (F : Information S) (Z : Lp ℝ 2 μ₀) (ha : 0 < a)
    {Y : ∀ i, ℝ → Ω i → Matrix (I i) (J i) ℝ}
    (hr : TailRates q z) (hn : Tendsto n atTop atTop)
    (hc : ∀ᶠ i in atTop, (Fintype.card (J i) : ℝ) = n i)
    (hm : ∀ᶠ i in atTop, (Fintype.card (I i) : ℝ)/n i ≤ M)
    (hy : ∀ᶠ i in atTop, BrownianInputs (μ i) (Y i))
    (hi : ∀ᶠ i in atTop, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      SpectralInputs (μ i) (normalized (Y i) t) (ν i) (g i) (h i) (n i) M q z) :
    ∃ G, HighProbability μ G ∧ ∀ (r : ℕ → ℕ), Tendsto r atTop atTop →
      ∀ ω : ∀ i, Ω (r i), (∀ᶠ i in atTop, ω i ∈ G (r i)) →
      Extracted.{u,v,w,x,y,f} (fun i s => Y (r i) s (ω i)) (n ∘ r) F Z a → TestR F Z a := by
  obtain ⟨G,hG,hb⟩ := brownian_rate_events.{u,v,w,o,b} hr hn hc hm hy hi
  refine ⟨G,hG,?_⟩
  intro r ht ω hw he
  obtain ⟨m,hm',hz,D,⟨H⟩,hid⟩ := he
  exact H.recovers ha (hb r ht ω hw m D.C.p D.C.measurable_p D.R hid)
end RegularCapacity.Remaining
end
