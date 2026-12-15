import RegularCapacity.Variance.Transition
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# Excluding a terminal switch by comparing remaining costs

B(t) and C(t) are the row cost and column variance left after t. The
average rates on adjacent intervals encode the two local monotonicities.
If the switch were too late, concavity of B would force more tail cost
than C permits. This argument does not use an endpoint derivative.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Slack

open Set

variable {B C : ℝ → ℝ} {Q : ℝ}

def avg (F : ℝ → ℝ) (x y : ℝ) := (F x - F y) / (y-x)

structure Costs (B C : ℝ → ℝ) : Prop where
  continuousB : ContinuousOn B (Icc 0 1)
  continuousC : ContinuousOn C (Icc 0 1)
  nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ B t
  feasible : ∀ t ∈ Icc (0 : ℝ) 1, B t ≤ C t
  row_pos : 0 < B 0
  initial : B 0 < C 0
  terminal : B 1 = C 1
  rates : ∀ x y z : ℝ, 0 ≤ x → x < y → y < z → z ≤ 1 →
    (∀ t ∈ Icc x z, B t < C t) →
    avg B x y ≤ avg B y z ∧ avg C y z ≤ avg C x y

theorem Costs.shape (h : Costs B C) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hp : ∀ t ∈ Icc a b, B t < C t) :
    ConcaveOn ℝ (Icc a b) B ∧ ConvexOn ℝ (Icc a b) C := by
  constructor
  · apply concaveOn_of_slope_anti_adjacent (convex_Icc a b)
    intro x y z hx hz hxy hyz
    have he := (h.rates x y z (ha.trans hx.1) hxy hyz (hz.2.trans hb)
      fun t ht => hp t (Icc_subset_Icc hx.1 hz.2 ht)).1
    simpa only [avg,← neg_div,neg_sub] using neg_le_neg he
  · apply convexOn_of_slope_mono_adjacent (convex_Icc a b)
    intro x y z hx hz hxy hyz
    have he := (h.rates x y z (ha.trans hx.1) hxy hyz (hz.2.trans hb)
      fun t ht => hp t (Icc_subset_Icc hx.1 hz.2 ht)).2
    simpa only [avg,← neg_div,neg_sub] using neg_le_neg he

theorem Costs.profile (h : Costs B C) : Profile (C - B) := by
  refine ⟨h.continuousC.sub h.continuousB,fun t ht => sub_nonneg.mpr (h.feasible t ht),
    sub_pos.mpr h.initial,sub_eq_zero.mpr h.terminal.symm,?_⟩
  intro a b ha hb hp
  obtain ⟨hB,hC⟩ := h.shape ha.le hb.le (fun t ht => sub_pos.mp (hp t ht))
  exact hC.sub hB

/-- A single sufficiently cheap tail already places the switch strictly
before time one. -/
theorem Costs.switch_bound (h : Costs B C) (tr : Transition (C - B) Q)
    {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (hc : C s < (1-s)*B 0/2) :
    Q ≤ (1+s)/2 := by
  by_contra! he
  let t := (1+s)/2
  have ht : t < Q := he
  have ht1 := ht.trans_le tr.range.2
  have hs1 := hs.2
  have hst : s < t := by unfold t; linarith
  have hbt := h.nonneg t ⟨hs.1.trans hst.le,ht1.le⟩
  have hbs := h.nonneg s ⟨hs.1,hs.2.le⟩
  have hcs := h.feasible s ⟨hs.1,hs.2.le⟩
  have h0 : 0 < s := hs.1.lt_of_ne (by
    intro eq
    rw [← eq] at hc
    linarith [h.initial,h.row_pos])
  have hB := (h.shape le_rfl ht1.le fun u hu =>
    sub_pos.mp (tr.before u ⟨hu.1,hu.2.trans_lt ht⟩)).1
  have h0t := h0.le.trans hst.le
  have hch := hB.neg.secant_mono_aux1 (left_mem_Icc.mpr h0t) (right_mem_Icc.mpr h0t) h0 hst
  simp only [Pi.neg_apply] at hch
  have hmul := mul_nonneg h0.le hbt
  have hlin := mul_le_mul_of_nonneg_right ht1.le hbs
  have htt : t = (1+s)/2 := rfl
  rw [htt] at hch hlin
  linarith


/-- In the paper H is twice the binary entropy of (1-s)/2. -/
theorem Costs.interior_switch (h : Costs B C) {H : ℝ → ℝ}
    (hlim : ContinuousAt H 1) (hzero : H 1 = 0)
    (htail : ∀ s ∈ Ico (0 : ℝ) 1, C s ≤ (1-s)*H s) :
    ∃! Q, Q ∈ Ioo (0 : ℝ) 1 ∧ Transition (C - B) Q := by
  obtain ⟨q,hq,huniq⟩ := h.profile.single_switch
  have ht := hlim.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
  have small := ht.eventually_lt_const (show H 1 < B 0/2 by rw [hzero]; linarith [h.row_pos])
  have hs : ∀ᶠ s in nhdsWithin (1 : ℝ) (Iio 1), s ∈ Ico (0 : ℝ) 1 :=
    Ico_mem_nhdsLT zero_lt_one
  obtain ⟨s,hsi,he⟩ := (hs.and small).exists
  have hc : C s < (1-s)*B 0/2 := by
    apply lt_of_le_of_lt (htail s hsi)
    rw [mul_div_assoc]
    exact mul_lt_mul_of_pos_left he (sub_pos.mpr hsi.2)
  have hq1 := (h.switch_bound hq hsi hc).trans_lt (show (1+s)/2 < 1 by linarith [hsi.2])
  exact ⟨q,⟨⟨hq.range.1,hq1⟩,hq⟩,fun r hr => huniq r hr.2⟩


/-- The integrated column tail estimate suffices for a strict split. -/
theorem Costs.entropy_switch (h : Costs B C)
    (htail : ∀ s ∈ Ico (0 : ℝ) 1, C s ≤ (1-s) * (2 * Real.binEntropy ((1-s)/2))) :
    ∃! Q, Q ∈ Ioo (0 : ℝ) 1 ∧ Transition (C - B) Q := by
  apply h.interior_switch (H := fun s => 2 * Real.binEntropy ((1-s)/2)) _ _ htail
  · fun_prop
  · simp

end RegularCapacity.Slack
end
