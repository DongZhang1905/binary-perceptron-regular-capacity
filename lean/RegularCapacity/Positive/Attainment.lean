import RegularCapacity.Positive.Feasible
import RegularCapacity.Columns.Compactness

/-!
# Attainment for Brownian observations

The positivity proof supplies a nonempty set of loads. The compactness
and closedness results then give an optimizer. This statement concerns
the remaining-variance problem and uses no algorithmic characterization.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Positive

open MeasureTheory Set Filter Topology
open Columns Projection Remaining
open ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {B : NNReal → Ω → ℝ} {F : Information Ω} {Z : Lp ℝ 2 μ}

theorem greatest (H : IsPreBrownianReal B μ) (hf : Reveals μ F B) (hz : ⇑Z =ᵐ[μ] B 1) :
    IsGreatest (loads F Z) (threshold F Z) := by
  have h₀ : seed ∈ loads F Z := ⟨seed_pos,feasible H hf hz⟩
  have hs := standard H hz
  exact ⟨maximizer hs ⟨seed,h₀⟩,fun _ h => le_csSup (bounded F hs) h⟩

theorem brownian_maximum (H : IsPreBrownianReal B μ) :
    IsGreatest (loads (natural H) (endpoint H)) (threshold (natural H) (endpoint H)) :=
  greatest H (revealed H) (endpoint_ae H)

theorem brownian_iff (H : IsPreBrownianReal B μ) {a : ℝ} (ha : 0 < a) :
    TestR (natural H) (endpoint H) a ↔ a ≤ threshold (natural H) (endpoint H) := by
  have ht := brownian_maximum H
  exact ⟨fun h => ht.2 ⟨ha,h⟩,fun h => ht.1.2.mono h⟩

theorem brownian_bounds (H : IsPreBrownianReal B μ) :
    (1:ℝ)/64000 ≤ threshold (natural H) (endpoint H) ∧
      threshold (natural H) (endpoint H) ≤ 2 := by
  have ht := (brownian_maximum H).1
  exact ⟨threshold_positive H,load_bound (standard H (endpoint_ae H)) ht.1 ht.2⟩
end RegularCapacity.Positive
end
