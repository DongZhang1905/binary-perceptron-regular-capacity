import RegularCapacity.Remaining.Recovery
import RegularCapacity.Remaining.Selection

/-!
# Probabilistic endpoint reduction

Separate the extraction of the empirical equations and construction
of the smoothed laws from the joint spectral estimates. This displays
the outstanding stochastic input to the endpoint argument.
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


variable {Ω : ℕ → Type o} {Ξ : ℕ → Type b}
variable [∀ i, MeasurableSpace (Ω i)] [∀ i, MeasurableSpace (Ξ i)]
variable {μ : ∀ i, Measure (Ω i)} {ν : ∀ i, Measure (Ξ i)}
variable [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
variable {g : ∀ i, Ξ i → I i → ℝ} {h : ∀ i, Ξ i → J i → ℝ}
variable {q : ℝ → ℝ → ℝ → ℝ} {z : ℝ → ℝ}


def Compactness (μ : ∀ i, Measure (Ω i))
    (Y : ∀ i, ℝ → Ω i → Matrix (I i) (J i) ℝ) (n : ℕ → ℝ)
    (bracket cost : ∀ i, Ω i → ℝ) (F : Information S) (Z : Lp ℝ 2 μ₀) (a : ℝ) : Prop :=
  ∃ E, HighProbability μ E ∧ ∀ ω : ∀ i, Ω i, (∀ᶠ i in atTop, ω i ∈ E i) →
    Tendsto (fun i => bracket i (ω i)) atTop (𝓝 0) →
    Tendsto (fun i => cost i (ω i)) atTop (𝓝 0) →
    ∃ r : ℕ → ℕ, Tendsto r atTop atTop ∧
      Extracted.{u,v,w,x,y,f} (fun i s => Y (r i) s (ω (r i))) (n ∘ r) F Z a

theorem endpoint_reduction (ha : 0 < a)
    {Y : ∀ i, ℝ → Ω i → Matrix (I i) (J i) ℝ}
    (hr : TailRates q z) (hn : Tendsto n atTop atTop)
    (hc : ∀ᶠ i in atTop, (Fintype.card (J i) : ℝ) = n i)
    (hm : ∀ᶠ i in atTop, (Fintype.card (I i) : ℝ)/n i ≤ M)
    (hy : ∀ᶠ i in atTop, BrownianInputs (μ i) (Y i))
    (hi : ∀ᶠ i in atTop, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      SpectralInputs (μ i) (normalized (Y i) t) (ν i) (g i) (h i) (n i) M q z)
    {bracket cost : ∀ i, Ω i → ℝ}
    (hX : Compactness.{u,v,w,o,x,y,f} μ Y n bracket cost F Z a)
    (hb : Small μ bracket) (hd : Small μ cost) :
    TestR F Z a := by
  obtain ⟨G,hG,hrec⟩ := recovery_events.{u,v,w,o,b,x,y,f} F Z ha hr hn hc hm hy hi
  obtain ⟨E,hE,hcomp⟩ := hX
  obtain ⟨ω,hw,hs,ht⟩ := choose_both (intersection hG hE) hb hd
  obtain ⟨r,hr',hex⟩ := hcomp ω (hw.mono fun _ h => h.2) hs ht
  exact hrec r hr' (fun i => ω (r i)) (hr'.eventually (hw.mono fun _ h => h.1)) hex
end RegularCapacity.Remaining
end
