import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A single transition for the remaining variance

Only closed intervals contained in the positive interior require convexity.
We first rule out a rightmost positive maximum in an interval's interior.
The derivative estimate then extends to the first zero by continuity.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Slack

open Set

variable {L : ℝ → ℝ} {Q : ℝ}

structure Profile (L : ℝ → ℝ) : Prop where
  continuous : ContinuousOn L (Icc 0 1)
  nonneg : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ L x
  initial : 0 < L 0
  terminal : L 1 = 0
  convex : ∀ a b : ℝ, 0 < a → b < 1 → (∀ t ∈ Icc a b, 0 < L t) →
    ConvexOn ℝ (Icc a b) L

private theorem level_compact {a b u : ℝ} (h : ContinuousOn L (Icc a b)) :
    IsCompact {x | x ∈ Icc a b ∧ L x = u} :=
  isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_eq h (continuousOn_const (c := u))) (fun _ hx => hx.1)

theorem Profile.strict_drop (h : Profile L) {x y : ℝ} (hx : 0 ≤ x)
    (hxy : x < y) (hy : y ≤ 1) (hp : 0 < L y) : L y < L x := by
  by_contra! hb
  have hc := h.continuous.mono (Icc_subset_Icc hx le_rfl)
  have hym : y ∈ Icc x 1 := ⟨hxy.le,hy⟩
  obtain ⟨m,hm,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨y,hym⟩ hc
  have ha := isMaxOn_iff.mp hmax
  obtain ⟨r,⟨hr,he⟩,hlast⟩ := (level_compact (u := L m) hc).exists_isGreatest ⟨m,hm,rfl⟩
  have hpos : 0 < L r := he.symm ▸ hp.trans_le (ha y hym)
  have hxr : x < r := by
    rcases hr.1.eq_or_lt with hx'|hx'
    · have hye : L y = L m := le_antisymm (ha y hym) (by rw [← he,← hx']; exact hb)
      exact False.elim (hxy.not_ge ((hlast (show y ∈ {x' | x' ∈ Icc x 1 ∧ L x' = L m}
        from ⟨hym,hye⟩)).trans hx'.ge))
    · exact hx'
  have hr1 : r < 1 := hr.2.lt_of_ne (by intro heq; rw [heq,h.terminal] at hpos; exact lt_irrefl _ hpos)
  obtain ⟨d,hd,hdist⟩ := Metric.continuousAt_iff.mp
    (hc.continuousAt (Icc_mem_nhds hxr hr1)) (L r) hpos
  obtain ⟨e,he0,he'⟩ := exists_between
    (lt_min hd (lt_min (sub_pos.mpr hxr) (sub_pos.mpr hr1)))
  obtain ⟨hed,heL,heR⟩ := lt_min_iff.mp he' |>.imp_right lt_min_iff.mp
  have hL : x < r-e := by linarith
  have hR : r+e < 1 := by linarith
  have hv : ConvexOn ℝ (Icc (r-e) (r+e)) L := by
    apply h.convex _ _ (hx.trans_lt hL) hR
    intro t ht
    obtain ⟨htl,htr⟩ := ht
    have htd : dist t r < d := by
      rw [Real.dist_eq,abs_lt]
      constructor <;> linarith
    have hh := hdist htd
    rw [Real.dist_eq,abs_lt] at hh
    linarith
  have hle : r-e ≤ r+e := by linarith
  have hmid := hv.secant_mono_aux1 (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle)
    (show r-e < r by linarith) (show r < r+e by linarith)
  have hleft := ha (r-e) ⟨hL.le,by linarith⟩
  have hright : r+e ∈ Icc x 1 := ⟨by linarith,hR.le⟩
  have hstrict : L (r+e) < L m := (ha _ hright).lt_of_ne (by
    intro eq
    have := hlast (show r+e ∈ {x' | x' ∈ Icc x 1 ∧ L x' = L m} from ⟨hright,eq⟩)
    linarith)
  rw [he] at hmid
  nlinarith [mul_le_mul_of_nonneg_left hleft he0.le,mul_lt_mul_of_pos_left hstrict he0]


structure Transition (L : ℝ → ℝ) (Q : ℝ) : Prop where
  range : Q ∈ Ioc (0 : ℝ) 1
  before : ∀ x ∈ Ico (0 : ℝ) Q, 0 < L x
  after : ∀ x ∈ Icc Q 1, L x = 0

theorem Profile.single_switch (h : Profile L) : ∃! Q, Transition L Q := by
  obtain ⟨q,⟨hq,hz⟩,hmin⟩ := (level_compact (u := 0) h.continuous).exists_isLeast
    ⟨1,⟨zero_le_one,le_rfl⟩,h.terminal⟩
  have hq0 := hq.1.lt_of_ne (by intro e; rw [← e] at hz; exact h.initial.ne hz.symm)
  have before : ∀ x ∈ Ico (0 : ℝ) q, 0 < L x := by
    intro x hx
    have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1,hx.2.le.trans hq.2⟩
    exact (h.nonneg x hx').lt_of_ne fun e =>
      hx.2.not_ge (hmin (show x ∈ {x | x ∈ Icc (0 : ℝ) 1 ∧ L x = 0} from ⟨hx',e.symm⟩))
  have after : ∀ x ∈ Icc q 1, L x = 0 := by
    intro x hx
    rcases hx.1.eq_or_lt with rfl|hlt
    · exact hz
    have hnn := h.nonneg x ⟨hq.1.trans hx.1,hx.2⟩
    by_contra hn
    have hp := hnn.lt_of_ne (Ne.symm hn)
    have := h.strict_drop hq.1 hlt hx.2 hp
    linarith
  refine ⟨q,⟨⟨hq0,hq.2⟩,before,after⟩,?_⟩
  intro r hr
  apply le_antisymm
  · by_contra! ht
    exact (hr.before q ⟨hq.1,ht⟩).ne hz.symm
  · by_contra! ht
    exact (before r ⟨hr.range.1.le,ht⟩).ne (hr.after r ⟨le_rfl,hr.range.2⟩).symm

/-- This bound does not assume differentiability at the switch itself. -/
theorem Transition.chord (s : Transition L Q) (h : Profile L)
    {x d : ℝ} (hx : x ∈ Ioo (0 : ℝ) Q) (hd : HasDerivAt L d x) :
    d ≤ -L x / (Q-x) := by
  have hc := h.continuous.mono (Icc_subset_Icc hx.1.le s.range.2)
  have closed : IsClosed {y | y ∈ Icc x Q ∧ d*(y-x) ≤ L y - L x} :=
    isClosed_Icc.isClosed_le (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
      (hc.sub continuousOn_const)
  have hsub : Ioo x Q ⊆ {y | y ∈ Icc x Q ∧ d*(y-x) ≤ L y - L x} := by
    intro y hy
    change x < y ∧ y < Q at hy
    have hv := h.convex x y hx.1 (hy.2.trans_le s.range.2)
      fun t ht => s.before t ⟨hx.1.le.trans ht.1,ht.2.trans_lt hy.2⟩
    have hd' := hv.le_slope_of_hasDerivAt (left_mem_Icc.mpr hy.1.le)
      (right_mem_Icc.mpr hy.1.le) hy.1 hd
    rw [slope_def_field,le_div_iff₀ (sub_pos.mpr hy.1)] at hd'
    exact ⟨⟨hy.1.le,hy.2.le⟩,hd'⟩
  have hc' := closure_minimal hsub closed
  rw [closure_Ioo hx.2.ne] at hc'
  have hr := (hc' (right_mem_Icc.mpr hx.2.le)).2
  rw [s.after Q ⟨le_rfl,s.range.2⟩,zero_sub] at hr
  exact (le_div_iff₀ (sub_pos.mpr hx.2)).mpr hr

theorem Transition.rates_before (s : Transition L Q) (h : Profile L)
    {x b c : ℝ} (hx : x ∈ Ioo (0 : ℝ) Q) (hd : HasDerivAt L (b-c) x) : b < c := by
  have hp := s.before x ⟨hx.1.le,hx.2⟩
  exact sub_neg.mp ((s.chord h hx hd).trans_lt
    (div_neg_of_neg_of_pos (neg_neg_of_pos hp) (sub_pos.mpr hx.2)))

theorem Transition.rates_after (s : Transition L Q)
    {x b c : ℝ} (hx : x ∈ Ioo Q 1) (hd : HasDerivAt L (b-c) x) : b = c := by
  have hz : HasDerivAt L 0 x := by
    apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    exact Filter.Eventually.mono (Icc_mem_nhds hx.1 hx.2) fun y hy => s.after y hy
  exact sub_eq_zero.mp (hd.unique hz)

end RegularCapacity.Slack
end
