import RegularCapacity.Smoothing.Positive

/-!
# The row identities at the switch and comparison to the left column rate
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Smoothing

open MeasureTheory Filter Topology Set
open Polarization Bridge Remaining
open ProbabilityTheory Projection RegularCapacity.Positive
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}
variable {B : NNReal → Ω → ℝ}
open Brownian Tightness
variable (H : IsPreBrownianReal B μ) {s t r : NNReal}
variable [IsProbabilityMeasure μ] {P : Columns.Path} {D : Lp ℝ 2 μ}
variable {q : NNReal}
variable {U f : ℝ → ℝ}

theorem rate_le (hq : 0 < q)
    (hs : ∀ u ∈ Ico 0 (q:ℝ), row H D u < capacityAt P.h u)
    (he : row H D q = capacityAt P.h q)
    (hm : Monotone U) (hl : LipschitzWith 1 U) (h : Represents H D q U)
    {c : ℝ} (hc : Tendsto (fun u => Slack.avg (capacityAt P.h) u q) (𝓝[<] (q:ℝ)) (𝓝 c)) :
    threshold (natural H) (endpoint H)*energy (deriv (displacement q U))/q ≤ c := by
  apply le_of_tendsto_of_tendsto (left_rate H hq hm hl h) hc
  filter_upwards [Ioo_mem_nhdsLT (NNReal.coe_pos.2 hq)] with u hu
  rw [Slack.avg,Slack.avg,he]
  exact div_le_div_of_nonneg_right
    (sub_le_sub (hs u ⟨hu.1.le,hu.2⟩).le le_rfl) (sub_nonneg.2 hu.2.le)

/-- Both energies refer to the same payoff and the same standard
normal. A left limit for the average column rate suffices. -/
theorem at_tight (hq : 0 < q) (hq₁ : q ≤ 1)
    (hd : Optimum (natural H) (endpoint H) P D)
    (hs : ∀ u ∈ Ico 0 (q:ℝ), row H D u < capacityAt P.h u)
    (he : row H D q = capacityAt P.h q) :
    ∃ U : ℝ → ℝ, (∀ x, 0 ≤ U x) ∧ Monotone U ∧ LipschitzWith 1 U ∧ Represents H D q U ∧
      threshold (natural H) (endpoint H)*energy (displacement q U) =
        (∫ s in Ioc 0 (q:ℝ), P.h s^2) ∧
      ∀ c : ℝ, Tendsto (fun u => Slack.avg (capacityAt P.h) u q) (𝓝[<] (q:ℝ)) (𝓝 c) →
        0 < threshold (natural H) (endpoint H)*energy (deriv (displacement q U))/q ∧
          threshold (natural H) (endpoint H)*energy (deriv (displacement q U))/q ≤ c := by
  obtain ⟨U,hn,hm,hl,h⟩ := shape H hq hq₁ hd hs
  refine ⟨U,hn,hm,hl,h,equality H hd hq₁ h hl.continuous.measurable he,fun c hc => ?_⟩
  exact ⟨rate_positive H hq hq₁ hd hs hm hl h,rate_le H hq hs he hm hl h hc⟩

end RegularCapacity.Smoothing
end
