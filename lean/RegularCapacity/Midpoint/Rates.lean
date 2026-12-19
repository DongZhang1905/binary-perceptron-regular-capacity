import RegularCapacity.Midpoint.Absolute
import RegularCapacity.Variance.Speed

/-!
# Rates on both sides of the unique switch without a density assumption
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Midpoint

open MeasureTheory Filter Topology Set
open Columns Projection ProbabilityTheory Tightness RegularCapacity.Positive
open Bridge
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {B : NNReal → Ω → ℝ} {D : Lp ℝ 2 μ} {P : Columns.Path}
variable (H : IsPreBrownianReal B μ)

theorem column_deriv (P : Columns.Path) :
    ∀ᵐ t ∂volume, t ∈ Ioo (0:ℝ) 1 → HasDerivAt (capacityAt P.h) (-(P.h t^2)) t := by
  have hi : IntervalIntegrable (fun u => P.h u^2) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 (P.integrable_sq 0 1)
  filter_upwards [Slack.tail_deriv_ae hi] with t ht
  intro hu
  apply (ht ⟨hu.1.le,hu.2.le⟩).congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds hu.2] with x hx
  exact (intervalIntegral.integral_of_le hx.le).symm

theorem slack_deriv (hd : Optimum (natural H) (endpoint H) P D) :
    ∀ᵐ t ∂volume, t ∈ Ioo (0:ℝ) 1 →
      HasDerivAt (capacityAt P.h - row H D) (rate H D t - P.h t^2) t := by
  have hdif := (absolute H hd).ae_differentiableAt
  rw [uIcc_of_le zero_le_one] at hdif
  filter_upwards [hdif,column_deriv P] with t hb hc
  intro ht
  rw [rate,show -deriv (row H D) t-P.h t^2 = -(P.h t^2)-deriv (row H D) t by ring]
  exact (hc ht).sub (hb ⟨ht.1.le,ht.2.le⟩).hasDerivAt

theorem rates (hd : Optimum (natural H) (endpoint H) P D) {q : ℝ}
    (ht : Slack.Transition (capacityAt P.h - row H D) q) :
    ∀ᵐ t ∂volume, (t ∈ Ioo (0:ℝ) q → rate H D t < P.h t^2) ∧
      (t ∈ Ioo q 1 → rate H D t = P.h t^2) := by
  filter_upwards [slack_deriv H hd] with t hd'
  refine ⟨fun hs => ht.rates_before (costs H hd).profile hs
    (hd' ⟨hs.1,hs.2.trans_le ht.range.2⟩),fun hs => ?_⟩
  exact ht.rates_after hs (hd' ⟨ht.range.1.le.trans_lt hs.1,hs.2⟩)

theorem attained_switch :
    ∃ P D, Optimum (natural H) (endpoint H) P D ∧
      ∃! q, q ∈ Ioo (0:ℝ) 1 ∧ Slack.Transition (capacityAt P.h - row H D) q ∧
        ∀ᵐ t ∂volume, (t ∈ Ioo (0:ℝ) q → rate H D t < P.h t^2) ∧
          (t ∈ Ioo q 1 → rate H D t = P.h t^2) := by
  obtain ⟨P,D,h⟩ := exists_optimum H (revealed H) (endpoint_ae H)
  obtain ⟨q,⟨hq,ht⟩,hu⟩ := unique_switch H h
  exact ⟨P,D,h,q,⟨hq,ht,rates H h ht⟩,fun s hs => hu s ⟨hs.1,hs.2.1⟩⟩

end RegularCapacity.Midpoint
end
