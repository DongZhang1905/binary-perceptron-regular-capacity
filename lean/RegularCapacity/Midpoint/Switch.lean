import RegularCapacity.Midpoint.Interval

/-!
# The unique interior transition for every optimal Brownian pair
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

theorem column (hd : Optimum (natural H) (endpoint H) P D) :
    ColumnMidpoint (row H D) (capacityAt P.h) := by
  rintro x z hx hxz hz ⟨ε,hε,hsl⟩
  refine midpoint hd.full hx hxz hz ?_
  intro a b ha hab hb
  refine Retiming.stationary H hd (hx.trans ha) hab.le (hb.trans hz) ?_
  intro t ht
  exact lt_of_lt_of_le (lt_add_of_pos_right _ hε) (hsl t (Icc_subset_Icc ha hb ht))

theorem costs (hd : Optimum (natural H) (endpoint H) P D) :
    Slack.Costs (row H D) (capacityAt P.h) := Bridge.costs H hd (column H hd)

theorem unique_switch (hd : Optimum (natural H) (endpoint H) P D) :
    ∃! Q, Q ∈ Ioo (0:ℝ) 1 ∧ Slack.Transition (capacityAt P.h - row H D) Q :=
  switch_of_column H hd (column H hd)

end RegularCapacity.Midpoint
end
