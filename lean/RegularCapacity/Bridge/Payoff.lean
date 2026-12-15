import RegularCapacity.Bridge.Closure

/-!
# A nonnegative Borel payoff at the endpoint of the initial slack interval
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Bridge

open MeasureTheory Filter Topology Set
open ProbabilityTheory Projection RegularCapacity.Positive
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}
variable {B : NNReal → Ω → ℝ}
open Brownian Tightness
variable (H : IsPreBrownianReal B μ) {s t r : NNReal}
variable [IsProbabilityMeasure μ] {P : Columns.Path} {D : Lp ℝ 2 μ}
variable {q : NNReal}

theorem payoff_nonneg (hd : Optimum (natural H) (endpoint H) P D) (ht : t ≤ 1) :
    ∀ᵐ ω ∂μ, 0 ≤ obs H t ω + (filtration H).predict t D ω := by
  have hh : 0 ≤ᵐ[μ] (⇑(endpoint H)+⇑D) := hd.terminal
  have ha := ((Lp.memLp (endpoint H)).integrable (by norm_num : (1:ENNReal) ≤ 2))
  have hb := ((Lp.memLp D).integrable (by norm_num : (1:ENNReal) ≤ 2))
  filter_upwards [condExp_nonneg (m := info H t) hh,condExp_add ha hb (info H t),
    terminal_condition H ht,(natural H).prediction t D] with ω hw ha' ht' hD
  rw [ha',Pi.add_apply,ht'] at hw
  rw [hD]
  exact hw

theorem payoff (hd : Optimum (natural H) (endpoint H) P D)
    (hq : 0 < q) (hq₁ : q ≤ 1) (hs : ∀ u ∈ Ico 0 (q:ℝ), row H D u < capacityAt P.h u) :
    ∃ U : ℝ → ℝ, Measurable U ∧ (∀ x, 0 ≤ U x) ∧
      ∀ᵐ ω ∂μ, B q ω + (filtration H).predict q D ω = U (B q ω) := by
  obtain ⟨f,hf,he⟩ := (single_iff H _ _).1 (single_end H hd hq hq₁ hs)
  refine ⟨fun x => max 0 (x+f x),measurable_const.max (measurable_id.add hf),
    fun _ => le_max_left _ _,?_⟩
  filter_upwards [he,payoff_nonneg H hd hq₁,obs_eq H q] with ω ha hb hc
  rw [hc,← ha,max_eq_right hb]

end RegularCapacity.Bridge
end
