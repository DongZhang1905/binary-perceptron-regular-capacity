import RegularCapacity.Bridge.Row
import RegularCapacity.Bridge.Chord

/-!
# Row monotonicity and reduction of the single-switch theorem to the column inequality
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
open Remaining

/-- Increasing average row costs, with no assumptions about the column
rates other than feasibility and optimality of the original pair. -/
theorem direction (hd : Optimum (natural H) (endpoint H) P D)
    {x y z : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hyz : y < z) (hz : z ≤ 1)
    (h : ∀ t ∈ Icc x z, row H D t < capacityAt P.h t) :
    Slack.avg (row H D) x y ≤ Slack.avg (row H D) y z :=
  local_avg (continuous H hd) (capacity_continuous P) (open_midpoint H hd) hx hxy hyz hz h

def ColumnMidpoint (b c : ℝ → ℝ) : Prop :=
  ∀ x z : ℝ, 0 ≤ x → x < z → z ≤ 1 →
    (∃ ε > 0, ∀ t ∈ Icc x z, b t + ε ≤ c t) →
      2*c ((x+z)/2) ≤ c x+c z

theorem column_avg {b c : ℝ → ℝ} (hb : ContinuousOn b (Icc 0 1))
    (hc : ContinuousOn c (Icc 0 1)) (hm : ColumnMidpoint b c)
    {x y z : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hyz : y < z) (hz : z ≤ 1)
    (h : ∀ t ∈ Icc x z, b t < c t) : Slack.avg c y z ≤ Slack.avg c x y := by
  obtain ⟨ε,he,hh⟩ := uniform hb hc hx (hxy.trans hyz).le hz h
  have hi : Slack.avg (-c) x y ≤ Slack.avg (-c) y z := by
    apply avg_le (hc.neg.mono (Icc_subset_Icc hx hz)) hxy hyz
    intro a d ha had hd
    have hu := hm a d (hx.trans ha) had (hd.trans hz)
      ⟨ε,he,fun t ht => hh t (Icc_subset_Icc ha hd ht)⟩
    simp only [Pi.neg_apply]
    linarith
  simpa only [Slack.avg,Pi.neg_apply,neg_sub_neg,← neg_div,neg_sub] using neg_le_neg hi

theorem costs (hd : Optimum (natural H) (endpoint H) P D)
    (hm : ColumnMidpoint (row H D) (capacityAt P.h)) :
    Slack.Costs (row H D) (capacityAt P.h) := by
  have hn : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ row H D t :=
    fun _ _ => mul_nonneg (pos H).le (sq_nonneg _)
  have hc := capacity_continuous P
  have hb := continuous H hd
  refine ⟨hb,hc,hn,hd.admissible.2,mul_pos (pos H) (nonconstant H hd.terminal),
    initial_slack H hd.full (pos H) hd.terminal hd.admissible,?_,?_⟩
  · apply le_antisymm (hd.admissible.2 1 ⟨zero_le_one,le_rfl⟩)
    simpa [capacityAt,row,filtration] using hn 1 ⟨zero_le_one,le_rfl⟩
  intro x y z hx hxy hyz hz h
  exact ⟨direction H hd hx hxy hyz hz h,column_avg hb hc hm hx hxy hyz hz h⟩

theorem switch_of_column (hd : Optimum (natural H) (endpoint H) P D)
    (hm : ColumnMidpoint (row H D) (capacityAt P.h)) :
    ∃! Q : ℝ, Q ∈ Ioo (0:ℝ) 1 ∧ Slack.Transition (capacityAt P.h - row H D) Q :=
  Entropy.switch hd.full (costs H hd hm)

end RegularCapacity.Bridge
end
