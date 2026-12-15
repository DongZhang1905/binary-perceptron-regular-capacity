import RegularCapacity.Obstruction.Lift
import RegularCapacity.Obstruction.Witness
import RegularCapacity.Positive.Attainment

/-!
# From the variational maximum to an upper bound for approximable outputs
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Obstruction

open Matrix MeasureTheory Filter Topology
open Spectral

open ProbabilityTheory Remaining Projection RegularCapacity.Positive
universe u v f
variable {S : Type f} [MeasurableSpace S] {μ₀ : Measure S} [IsProbabilityMeasure μ₀]
variable {B : NNReal → S → ℝ} {a : ℝ} {C : Experiment.{u} → Prop}

/-- The threshold is the actual attained Brownian variational value.
Only a family of lifts at the load in question is required here. -/
theorem above_threshold (H : IsPreBrownianReal B μ₀)
    (ha : threshold (natural H) (endpoint H) < a)
    (hl : Lifts C (natural H) (endpoint H) a)
    (hD : ∀ e, C e → Concentration e.μ e.D e.n) :
    ∃ b > 0, ∀ L : ℝ, ∃ d > 0, ∃ N : ℕ, ∀ T : Trial.{u,v}, (∀ x, C (T.frozen x)) →
      N ≤ T.e.n → |T.e.aspect-a| ≤ b → T.e.L ≤ L →
      T.chance b b ≤ Real.exp (-(d*T.e.n)) := by
  have h₀ := (brownian_maximum H).1.1.trans ha
  have ht := mt (brownian_iff H h₀).1 (not_le_of_gt ha)
  exact obstruction h₀ (exclude h₀ ht hl) hD

theorem witnessed_bound (H : IsPreBrownianReal B μ₀)
    (hl : Lifts C (natural H) (endpoint H) a)
    (hD : ∀ e, C e → Concentration e.μ e.D e.n) (hw : Witnessed.{u,v} C a) :
    a ≤ threshold (natural H) (endpoint H) := by
  by_contra! ha
  have h₀ := (brownian_maximum H).1.1.trans ha
  have ht := mt (brownian_iff H h₀).1 (not_le_of_gt ha)
  exact no_witness h₀ (exclude h₀ ht hl) hD hw

/-- In particular this covers any subset with additional algorithmic or
normalization requirements. The proof needs no assumption at equality. -/
theorem upper_bound (H : IsPreBrownianReal B μ₀) (A : Set ℝ)
    (hl : ∀ a ∈ A, threshold (natural H) (endpoint H) < a →
      Lifts C (natural H) (endpoint H) a)
    (hD : ∀ e, C e → Concentration e.μ e.D e.n)
    (hw : ∀ a ∈ A, Witnessed.{u,v} C a) :
    sSup A ≤ threshold (natural H) (endpoint H) := by
  apply Real.sSup_le _ (brownian_maximum H).1.1.le
  intro a ha
  by_contra! h
  exact not_le_of_gt h (witnessed_bound H (hl a ha h) hD (hw a ha))

end RegularCapacity.Obstruction
end
