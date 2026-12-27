import RegularCapacity.Carry.Structure

/-!
# The cost of a prefix after shrinking its time interval
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.ScalarClock

open MeasureTheory Filter Topology Set
open Slack
variable {B C : ℝ → ℝ} {Q s t u v w : ℝ} {p : ℝ → ℝ}

/-- B and C are remaining row and column costs. -/
structure Data (B C : ℝ → ℝ) (Q : ℝ) : Prop where
  costs : Costs B C
  cut : Transition (C-B) Q
  decreasing : AntitoneOn B (Icc 0 1)
  budget : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, s ≤ t → C s - C t ≤ t-s

variable (h : Data B C Q)
include h

theorem slack : AntitoneOn (C-B) (Icc 0 1) := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl|he
  · exact le_rfl
  rcases (h.costs.profile.nonneg y hy).eq_or_lt with hz|hp
  · rw [← hz];exact h.costs.profile.nonneg x hx
  exact (h.costs.profile.strict_drop hx.1 he hy.2 hp).le

theorem dominates (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (hst : s ≤ t) :
    B s - B t ≤ C s - C t := by
  have hh := slack h hs ht hst
  simp only [Pi.sub_apply] at hh
  linarith only [hh]

theorem column_decreasing : AntitoneOn C (Icc 0 1) := by
  intro s hs t ht hst
  linarith only [dominates h hs ht hst,h.decreasing hs ht hst]

theorem strict_head (ht : t ∈ Ioc (0:ℝ) 1) : C t < C 0 := by
  have he : (C-B) t < (C-B) 0 := by
    rcases (h.costs.profile.nonneg t ⟨ht.1.le,ht.2⟩).eq_or_lt with hz|hp
    · rw [← hz];exact h.costs.profile.initial
    exact h.costs.profile.strict_drop le_rfl ht.1 ht.2 hp
  simp only [Pi.sub_apply] at he
  linarith only [he,h.decreasing (left_mem_Icc.mpr zero_le_one) ⟨ht.1.le,ht.2⟩ ht.1.le]

theorem chord (hu : 0 ≤ u) (ht : t < Q) (hv : v ∈ Icc u t) :
    (B u-B v)*(t-u) ≤ (B u-B t)*(v-u) := by
  rcases hv.1.eq_or_lt with he|he
  · rw [← he];simp
  rcases hv.2.eq_or_lt with he'|he'
  · rw [he']
  have ha := (h.costs.rates u v t hu he he' (ht.le.trans h.cut.range.2)
    (fun x hx => sub_pos.mp (h.cut.before _ ⟨hu.trans hx.1,hx.2.trans_lt ht⟩))).1
  rw [avg,avg,div_le_div_iff₀ (sub_pos.mpr he) (sub_pos.mpr he')] at ha
  linarith only [ha]

theorem shrink (hs : 0 ≤ s) (hst : s < t) (ht : t < Q) (hu : u ∈ Icc (0:ℝ) 1) :
    u * (B (s*u) - B (t*u)) ≤ B s-B t := by
  have ht' := ht.le.trans h.cut.range.2
  have h₁ := mul_nonneg hs hu.1
  have h₂ := mul_le_of_le_one_right hs hu.2
  have h₃ := mul_le_of_le_one_right (hs.trans hst.le) hu.2
  have h₄ := mul_le_mul_of_nonneg_right hst.le hu.1
  have hB : B (t*u) ≤ B (s*u) := h.decreasing ⟨h₁,h₂.trans (hst.le.trans ht')⟩
    ⟨h₁.trans h₄,h₃.trans ht'⟩ h₄
  refine (mul_le_of_le_one_left (sub_nonneg.mpr hB) hu.2).trans ?_
  apply le_of_mul_le_mul_right _ (sub_pos.mpr (h₂.trans_lt hst))
  have he := chord h h₁ ht (show t*u ∈ Icc (s*u) t from ⟨h₄,h₃⟩)
  have hf := chord h h₁ ht (show s ∈ Icc (s*u) t from ⟨h₂,hst.le⟩)
  have hd := h.decreasing (show s*u ∈ Icc (0:ℝ) 1 from ⟨h₁,h₄.trans (h₃.trans ht')⟩)
    ⟨hs.trans hst.le,ht'⟩ (h₂.trans hst.le)
  have hΔ : t*u-s*u ≤ t-s := by
    rw [← sub_mul];exact mul_le_of_le_one_right (sub_nonneg.mpr hst.le) hu.2
  linarith only [he,hf,mul_le_mul_of_nonneg_left hΔ (sub_nonneg.mpr hd)]

end RegularCapacity.ScalarClock
end

/-!
# Solving for the time change by matching the two accumulated budgets
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.ScalarClock

open MeasureTheory Filter Topology Set
open Slack
variable {B C : ℝ → ℝ} {Q s t u v w : ℝ} {p : ℝ → ℝ}

def q (p : ℝ → ℝ) (t : ℝ) := t * p t

def charge (B C : ℝ → ℝ) (t u : ℝ) := u * (C 0 - B (t*u))

def Match (B C : ℝ → ℝ) (p : ℝ → ℝ) :=
  ∀ t ∈ Icc (0:ℝ) 1, p t ∈ Icc (0:ℝ) 1 ∧ charge B C t (p t) = C 0 - C t

theorem in_unit (ht : t ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1) :
    t*u ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg ht.1 hu.1,(mul_le_of_le_one_right ht.1 hu.2).trans ht.2⟩

theorem Match.range (hp : Match B C p) (ht : t ∈ Icc (0:ℝ) 1) : p t ∈ Icc (0:ℝ) 1 :=
  (hp t ht).1

theorem Match.valid (hp : Match B C p) (ht : t ∈ Icc (0:ℝ) 1) : q p t ∈ Icc (0:ℝ) 1 :=
  in_unit ht (hp.range ht)

variable (h : Data B C Q)
include h

theorem reserve (ht : t ∈ Icc (0:ℝ) 1) : 0 < C 0 - B t :=
  sub_pos.mpr ((h.decreasing (left_mem_Icc.mpr zero_le_one) ht ht.1).trans_lt h.costs.initial)

theorem charge_strict (ht : t ∈ Icc (0:ℝ) 1) :
    StrictMonoOn (charge B C t) (Icc 0 1) := by
  intro u hu v hv huv
  have hm := h.decreasing (in_unit ht hu) (in_unit ht hv) (mul_le_mul_of_nonneg_left huv.le ht.1)
  exact (mul_lt_mul_of_pos_right huv (reserve h (in_unit ht hu))).trans_le
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hm _) hv.1)

theorem exists_match : ∃ p, Match B C p := by
  have H (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      ∃ u ∈ Icc (0:ℝ) 1, charge B C t u = C 0-C t := by
    have hb : ContinuousOn (fun u => B (t*u)) (Icc (0:ℝ) 1) :=
      h.costs.continuousB.comp (continuous_const.mul continuous_id).continuousOn
        fun _ hu => in_unit ht hu
    have hc : ContinuousOn (charge B C t) (Icc 0 1) :=
      continuousOn_id.mul (continuousOn_const.sub hb)
    apply intermediate_value_Icc zero_le_one hc
    have hm := column_decreasing h (left_mem_Icc.mpr zero_le_one) ht ht.1
    simp only [charge,zero_mul,mul_one,one_mul]
    exact ⟨sub_nonneg.mpr hm,by linarith only [h.costs.feasible t ht]⟩
  choose! p hp he using H
  exact ⟨p,fun t ht => ⟨hp t ht,he t ht⟩⟩

theorem start (hp : Match B C p) : p 0 = 0 := by
  have hz := left_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  apply (charge_strict h hz).injOn (hp.range hz) hz
  rw [(hp _ hz).2]
  simp [charge]

theorem later (hp : Match B C p) (ht : t ∈ Icc Q 1) : p t = 1 := by
  have hu : t ∈ Icc (0:ℝ) 1 := ⟨h.cut.range.1.le.trans ht.1,ht.2⟩
  apply (charge_strict h hu).injOn (hp.range hu) (right_mem_Icc.mpr zero_le_one)
  have he : C t = B t := sub_eq_zero.mp (h.cut.after t ht)
  rw [(hp _ hu).2,he]
  simp [charge]

theorem positive (hp : Match B C p) (ht : t ∈ Ioc (0:ℝ) 1) : 0 < p t := by
  have hu := (hp _ ⟨ht.1.le,ht.2⟩)
  by_contra! hn
  have he := hu.2
  rw [le_antisymm hn hu.1.1,charge,zero_mul] at he
  linarith only [strict_head h ht,he]

end RegularCapacity.ScalarClock
end

/-!
# Monotonicity and absolute continuity of the two clocks
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.ScalarClock

open MeasureTheory Filter Topology Set
open Slack
variable {B C : ℝ → ℝ} {Q s t u v w : ℝ} {p : ℝ → ℝ}

variable (h : Data B C Q) (hp : Match B C p)
include h hp

theorem monotone : MonotoneOn p (Icc 0 1) := by
  intro s hs t ht hst
  rcases hst.eq_or_lt with rfl|hst
  · exact le_rfl
  rcases lt_or_ge t Q with htQ|htQ
  · apply ((charge_strict h ht).le_iff_le (hp.range hs) (hp.range ht)).mp
    rw [(hp _ ht).2]
    have ha := (shrink h hs.1 hst htQ (hp.range hs)).trans (dominates h hs ht hst.le)
    have he := (hp _ hs).2
    unfold charge at *
    linarith only [ha,he]
  rw [later h hp ⟨htQ,ht.2⟩]
  exact (hp.range hs).2

theorem strict : StrictMonoOn (q p) (Icc 0 1) := by
  intro s hs t ht hst
  exact (mul_le_mul_of_nonneg_left (monotone h hp hs ht hst.le) hs.1).trans_lt
    (mul_lt_mul_of_pos_right hst (positive h hp ⟨hs.1.trans_lt hst,ht.2⟩))

theorem speed (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (hst : s ≤ t) :
    p t - p s ≤ (C 0-B 0)⁻¹ * (t-s) := by
  have hq := (strict h hp).monotoneOn hs ht hst
  have h₁ := h.decreasing (hp.valid hs) (hp.valid ht) hq
  have h₂ := h.decreasing (left_mem_Icc.mpr zero_le_one) (hp.valid ht) (hp.valid ht).1
  have hu := sub_pos.mpr h.costs.initial
  rw [le_inv_mul_iff₀ hu]
  have h₃ := mul_le_mul_of_nonneg_right (sub_le_sub_left h₂ (C 0))
    (sub_nonneg.mpr (monotone h hp hs ht hst))
  have h₄ := mul_le_mul_of_nonneg_left h₁ (hp.range hs).1
  have he := (hp _ ht).2
  have hf := (hp _ hs).2
  unfold charge at he hf
  unfold q at h₃ h₄
  linarith only [h.budget _ hs _ ht hst,h₃,h₄,he,hf]

theorem lipschitz : LipschitzOnWith ((C 0-B 0)⁻¹).toNNReal p (Icc 0 1) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro s hs t ht
  rw [Real.dist_eq,Real.dist_eq,Real.coe_toNNReal _ (inv_nonneg.mpr
    (sub_pos.mpr h.costs.initial).le)]
  rcases le_total s t with hst|hts
  · rw [abs_sub_comm,abs_sub_comm s,abs_of_nonneg (sub_nonneg.mpr (monotone h hp hs ht hst)),
      abs_of_nonneg (sub_nonneg.mpr hst)]
    exact speed h hp hs ht hst
  rw [abs_of_nonneg (sub_nonneg.mpr (monotone h hp ht hs hts)),abs_of_nonneg (sub_nonneg.mpr hts)]
  exact speed h hp ht hs hts

theorem absolute : AbsolutelyContinuousOnInterval p 0 1 := by
  have hl := lipschitz h hp
  rw [← uIcc_of_le zero_le_one] at hl
  exact hl.absolutelyContinuousOnInterval

theorem clock_ac : AbsolutelyContinuousOnInterval (q p) 0 1 :=
  ((LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval).mul (absolute h hp))

end RegularCapacity.ScalarClock
end
