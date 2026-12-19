import RegularCapacity.Midpoint.Rates
import RegularCapacity.Smoothing.Profile

/-!
# A uniform positive lower bound on every pre-switch average column rate
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Split

open MeasureTheory Filter Topology Set
open Columns Projection ProbabilityTheory Tightness RegularCapacity.Positive
open Bridge
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {B : NNReal → Ω → ℝ} {D : Lp ℝ 2 μ} {P : Columns.Path}
variable (H : IsPreBrownianReal B μ)
open Smoothing Retiming Slack
variable {q : NNReal} {U : ℝ → ℝ} {r t u : ℝ}

theorem transition (hd : Optimum (natural H) (endpoint H) P D)
    (hi : Initial H D P q U) : Transition (capacityAt P.h - row H D) q := by
  obtain ⟨w,⟨hw,ht⟩,_⟩ := Midpoint.unique_switch H hd
  have he : (q : ℝ) = w := by
    apply le_antisymm
    · by_contra! h
      exact (hi.contact.before w ⟨hw.1.le,h⟩).ne
        (sub_eq_zero.mp (ht.after w ⟨le_rfl,hw.2.le⟩)).symm
    by_contra! h
    exact (sub_pos.mp (ht.before q ⟨q.coe_nonneg,h⟩)).ne hi.contact.eq
  rwa [he]

theorem average (hd : Optimum (natural H) (endpoint H) P D) (hi : Initial H D P q U)
    (hr : 0 ≤ r) (hrt : r < t) (hu : t < u) (huq : u < q) :
    avg (row H D) u q ≤ avg (capacityAt P.h) r t := by
  let c := capacityAt P.h
  have hq : (q:ℝ) ≤ 1 := NNReal.coe_le_coe.2 hi.contact.lt.le
  have h₀ := hr.trans (hrt.trans hu).le
  have h₁ : avg c t u ≤ avg c r t :=
    ((Midpoint.costs H hd).rates r t u hr hrt hu (huq.le.trans hq)
      (fun _ hx => hi.contact.before _ ⟨hr.trans hx.1,hx.2.trans_lt huq⟩)).2
  have hc : ContinuousOn c (Icc u (q:ℝ)) :=
    (capacity_continuous P).mono (Icc_subset_Icc h₀ hq)
  have hclosed : IsClosed {v | v ∈ Icc u (q:ℝ) ∧ c u - c v ≤ avg c r t * (v-u)} :=
    isClosed_Icc.isClosed_le (continuousOn_const.sub hc)
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  have sub : Ioo u (q:ℝ) ⊆ {v | v ∈ Icc u (q:ℝ) ∧ c u - c v ≤ avg c r t * (v-u)} := by
    intro v hv
    have ha : avg c u v ≤ avg c t u :=
      ((Midpoint.costs H hd).rates t u v (hr.trans hrt.le) hu hv.1 (hv.2.le.trans hq)
        (fun _ hx => hi.contact.before _ ⟨(hr.trans hrt.le).trans hx.1,hx.2.trans_lt hv.2⟩)).2
    exact ⟨⟨hv.1.le,hv.2.le⟩,(div_le_iff₀ (sub_pos.2 hv.1)).1 (ha.trans h₁)⟩
  have hh := closure_minimal sub hclosed
  rw [closure_Ioo huq.ne] at hh
  have hi' := (hh (right_mem_Icc.mpr huq.le)).2
  rw [avg,hi.contact.eq,div_le_iff₀ (sub_pos.2 huq)]
  exact (sub_le_sub (hi.contact.before u ⟨h₀,huq⟩).le le_rfl).trans hi'

theorem floor (hd : Optimum (natural H) (endpoint H) P D) (hi : Initial H D P q U)
    (hr : 0 ≤ r) (hrt : r < t) (ht : t < q) :
    cost H q U * (t-r) ≤ spent P r t := by
  have hb : cost H q U ≤ avg (capacityAt P.h) r t := by
    refine le_of_tendsto hi.limit ?_
    filter_upwards [Ioo_mem_nhdsLT ht] with u hu
    exact average H hd hi hr hrt hu.1 hu.2
  rw [avg,le_div_iff₀ (sub_pos.2 hrt),
    split_at P hrt.le (ht.le.trans (NNReal.coe_le_coe.2 hi.contact.lt.le)),
    add_sub_cancel_right] at hb
  exact hb

end RegularCapacity.Split
end
