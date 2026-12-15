import RegularCapacity.Positive.Filtration
import RegularCapacity.Positive.Budget

/-!
# A positive feasible load without a Bessel-process construction

Every deterministic Brownian time has its usual Gaussian law. The
finite correction covers the endpoint up to the final increment.
Its error tends to zero while its total and prediction costs satisfy
the same column budgets for all truncations.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Positive

open MeasureTheory Set Filter Topology
open Columns Projection Remaining
open ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {B : NNReal → Ω → ℝ} {F : Information Ω} {Z : Lp ℝ 2 μ}

def seed : ℝ := 1/64000

theorem seed_pos : 0 < seed := by norm_num [seed]

theorem seed_budget (H : IsPreBrownianReal B μ) (hf : Reveals μ F B) (n : ℕ) :
    Within (F.past μ) seed (capacityAt examplePath.h 0) (capacityAt examplePath.h)
      (partialSum H 1 n) := by
  constructor
  · apply le_trans _ (budget ⟨le_rfl,zero_le_one⟩)
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (total_norm H zero_lt_one n) 2) seed_pos.le).trans
    norm_num [seed]
  · intro r hr
    apply le_trans _ (budget hr)
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (tail_norm H hf zero_lt_one n r hr.2) 2) seed_pos.le).trans
    exact le_of_eq (by unfold seed; ring)

theorem feasible (H : IsPreBrownianReal B μ) (hf : Reveals μ F B)
    (hZ : ⇑Z =ᵐ[μ] B 1) : TestR F Z seed := by
  refine ⟨examplePath,example_full,?_⟩
  apply feasible_of_approx seed_pos
  intro ε hε
  obtain ⟨n,hn⟩ := (to_zero.eventually_le_const (sq_pos_of_pos hε)).exists
  exact ⟨partialSum H 1 n,seed_budget H hf n,(last_error H hZ 1 n).trans
    ((Real.sqrt_le_iff).mpr ⟨hε.le,hn⟩)⟩

theorem natural_feasible (H : IsPreBrownianReal B μ) :
    seed ∈ loads (natural H) (endpoint H) :=
  ⟨seed_pos,feasible H (revealed H) (endpoint_ae H)⟩

theorem threshold_positive (H : IsPreBrownianReal B μ) :
    seed ≤ threshold (natural H) (endpoint H) :=
  le_csSup (bounded _ (standard H (endpoint_ae H))) (natural_feasible H)
end RegularCapacity.Positive
end
