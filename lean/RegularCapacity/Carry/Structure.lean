import RegularCapacity.Carry.Optimum

/-!
# Sharp remaining budgets, monotone versions and the unique switch
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Carry

open MeasureTheory Filter Topology Set
open ProbabilityTheory Projection RegularCapacity.Positive Brownian
open scoped InnerProductSpace
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {B : NNReal → Ω → ℝ} (H : IsPreBrownianReal B μ)
variable {D W : Lp ℝ 2 μ} {P : Columns.Path} {s t : NNReal}
open Bridge
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM MathFin.FilteredIto.CommonPredictable
open Stochastic
open MathFin.ItoIntegralProcessGeneral
variable {f : Integrand H}
variable {x a : ℝ}

def slack (P : Columns.Path) (f : Integrand H) (t : ℝ) :=
  ∫ u in Ioc t 1, P.h u^2 - rate H Canonical.value f u

theorem slack_eq (P : Columns.Path) (x : ℝ) (f : Integrand H) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) :
    slack H P f t = (capacityAt P.h - row H (correction H x f)) t := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
    (integrable H Canonical.value f)
  rw [slack,integral_sub (P.integrable_sq t 1) (hi.mono_set (Ioc_subset_Ioc ht.1 le_rfl)),
    Pi.sub_apply,row_identity H x f ht,Slack.tail,intervalIntegral.integral_of_le ht.2]
  rfl

theorem transition_iff (P : Columns.Path) (x : ℝ) (f : Integrand H) (Q : ℝ) :
    Slack.Transition (slack H P f) Q ↔
      Slack.Transition (capacityAt P.h - row H (correction H x f)) Q := by
  constructor
  · intro h
    refine ⟨h.range,fun r hr => ?_,fun r hr => ?_⟩
    · rw [← slack_eq H _ x f ⟨hr.1,hr.2.le.trans h.range.2⟩]
      exact h.before r hr
    rw [← slack_eq H _ x f ⟨h.range.1.le.trans hr.1,hr.2⟩]
    exact h.after r hr
  intro h
  refine ⟨h.range,fun r hr => ?_,fun r hr => ?_⟩
  · rw [slack_eq H _ x f ⟨hr.1,hr.2.le.trans h.range.2⟩]
    exact h.before r hr
  rw [slack_eq H _ x f ⟨h.range.1.le.trans hr.1,hr.2⟩]
  exact h.after r hr

structure Before (P : Columns.Path) (f : Integrand H) (Q : ℝ) : Prop where
  versions : ∃ b c : ℝ → ℝ, MonotoneOn b (Ioo 0 Q) ∧ AntitoneOn c (Ioo 0 Q) ∧
    ∀ᵐ t ∂volume, t ∈ Ioo 0 Q → b t = rate H Canonical.value f t ∧ c t = P.h t^2
  comparison : ∀ᵐ t ∂volume, (t ∈ Ioo (0:ℝ) Q → rate H Canonical.value f t < P.h t ^ 2) ∧
    (t ∈ Ioo Q 1 → rate H Canonical.value f t = P.h t ^ 2)

theorem before (hc : Feasible H Canonical.value P x f) {Q : ℝ}
    (ht : Slack.Transition (slack H P f) Q) : Before H P f Q := by
  have hd := optimum_of_feasible H hc
  have hq := (transition_iff H P x f Q).mp ht
  obtain ⟨h₁,h₂⟩ := monotone (Midpoint.costs H hd) hq
  constructor
  · refine ⟨_,_,h₁,h₂,?_⟩
    filter_upwards [derivative H x f,Midpoint.column_deriv P] with t hb hct
    intro hu
    have hm : t ∈ Ioo (0:ℝ) 1 := ⟨hu.1,hu.2.trans_le ht.range.2⟩
    exact agree (hb hm) (hct hm)
  filter_upwards [Midpoint.rates H hd hq,derivative H x f] with t hb hd'
  have hs (h : t ∈ Ioo (0:ℝ) 1) :
      rate H Canonical.value f t = Midpoint.rate H (correction H x f) t := by
    rw [Midpoint.rate,(hd' h).deriv,neg_neg]
  constructor
  · intro hu
    rw [hs ⟨hu.1,hu.2.trans_le ht.range.2⟩]
    exact hb.1 hu
  intro hu
  rw [hs ⟨ht.range.1.trans hu.1,hu.2⟩]
  exact hb.2 hu

theorem structure_at_maximum (hc : Feasible H Canonical.value P x f) :
    (∀ᵐ z ∂Stochastic.ν H, 1 + f z ∈ Icc (0:ℝ) 1) ∧
    Canonical.value*x^2 + (∫ u in Ioc (0:ℝ) 1, rate H Canonical.value f u) =
      capacityAt P.h 0 ∧
    ∃! Q, Q ∈ Ioo (0:ℝ) 1 ∧ Slack.Transition (slack H P f) Q ∧ Before H P f Q := by
  have hd := optimum_of_feasible H hc
  refine ⟨?_,exact_total H hc,?_⟩
  · filter_upwards [bounded H hd (represented H x f)] with z hz
    exact ⟨by linarith [hz.1],by linarith [hz.2]⟩
  obtain ⟨Q,⟨hr,ht⟩,hu⟩ := Midpoint.unique_switch H hd
  have hs := (transition_iff H P x f Q).mpr ht
  exact ⟨Q,⟨hr,hs,before H hc hs⟩,fun y hy => hu y
    ⟨hy.1,(transition_iff H _ x _ y).mp hy.2.1⟩⟩

end RegularCapacity.Carry
end
