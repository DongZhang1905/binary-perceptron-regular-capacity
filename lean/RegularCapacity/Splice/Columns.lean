import RegularCapacity.Splice.Suffix
import RegularCapacity.Prefix.Budget

/-!
# An entire column path for any admissible continuation
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Splice

open MeasureTheory Filter Topology Set
open Columns Projection Retiming
open Continuation (time)
variable {a Q t s : ℝ} {P : Columns.Path} {f U : ℝ → ℝ}
open Smoothing
variable {C : Columns.Path}
variable (h : Prefix.Data a Q f U) (ha : 0 < a)

/-- The physical path supplies both initial budgets and retains the exact
remaining affinity of the continuation after linear rescaling. -/
structure Supply (P C : Columns.Path) (a Q : ℝ) (U : ℝ → ℝ) : Prop where
  full : Full P
  total : a * energy (displacement Q U) ≤ Retiming.spent P 0 Q
  before : ∀ t ∈ Icc 0 Q, ∀ v ∈ Icc (0:ℝ) 1, t = Q*(1-v^2) →
    a * variance (displacement Q U) v ≤ Retiming.spent P t Q
  after : ∀ s ∈ Icc (0:ℝ) 1,
    capacityAt P.h (time Q s) = (1-Q)*capacityAt C.h s

theorem compatible (hc : MeasurePreserving f normal (C.state 0).μ) :
    Meets (Prefix.path h ha) (suffix C Q) Q := by
  intro p _
  rw [suffix_state,Law.eval,Law.eval,← (Prefix.terminal h ha).map_eq,← hc.map_eq]

theorem left {R : Columns.Path} (he : Meets P R Q) (s : ℝ) :
    Retiming.spent (Columns.join he) s Q = Retiming.spent P s Q := by
  unfold Retiming.spent
  rw [integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  simp only [Columns.Path.h,Columns.join,ite_eq_right hx.2.not_ge]

theorem right {R : Columns.Path} (he : Meets P R Q) (ht : Q ≤ t) :
    capacityAt (Columns.join he).h t = capacityAt R.h t := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [he.after (ht.trans hx.1.le)]

theorem supply (hc : MeasurePreserving f normal (C.state 0).μ)
    (hp : Control C) (hr : (C.state 0).remaining = 1-Q) :
    Supply (Columns.join (compatible h ha hc)) C a Q U := by
  have he := compatible h ha hc
  refine ⟨he.full (Ioo_subset_Icc_self h.range) (Prefix.evolves h ha) (Prefix.initial h ha)
    (suffix_evolves h.range.2 hp hr),?_,?_,?_⟩
  · rw [left]
    exact Prefix.total h ha
  · intro t ht v hv hv'
    rw [left]
    exact Prefix.tail_cost h ha ht hv hv'
  intro s hs
  rw [right he (Continuation.times h.range.2 hs).1]
  exact suffix_budget C h.range.2 hs.2

end RegularCapacity.Splice
end
