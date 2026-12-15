import RegularCapacity.Variance.Interior
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Integrated rates and the entropy estimate

Representatives for monotonicity are local and may differ from the rates
on null sets. The endpoint t = 1 is excluded in the comparison of integrands.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Slack

open Set MeasureTheory

def tail (f : ℝ → ℝ) (s : ℝ) := ∫ t in s..(1 : ℝ), f t

variable {f b c : ℝ → ℝ} {x y z : ℝ}

theorem tail_continuous (hf : IntervalIntegrable f volume 0 1) :
    ContinuousOn (tail f) (Icc 0 1) := by
  have hi : IntegrableOn f (uIcc 0 1) volume := by
    rw [uIcc_of_le zero_le_one]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hf
  have hc := intervalIntegral.continuousOn_primitive_interval_left hi
  rw [uIcc_of_le zero_le_one] at hc
  unfold tail
  exact hc

private theorem subint (hf : IntervalIntegrable f volume 0 1)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) : IntervalIntegrable f volume x y := by
  apply hf.mono_set
  rw [uIcc_of_le hxy,uIcc_of_le zero_le_one]
  exact Icc_subset_Icc hx hy

theorem tail_drop (hf : IntervalIntegrable f volume 0 1)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    tail f x - tail f y = ∫ t in x..y, f t := by
  have ha := intervalIntegral.integral_add_adjacent_intervals (subint hf hx hxy hy)
    (subint hf (hx.trans hxy) hy le_rfl)
  unfold tail
  exact sub_eq_iff_eq_add.mpr ha.symm

private theorem avg_le (hf : IntervalIntegrable f volume 0 1)
    (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1) {u : ℝ}
    (h : ∀ᵐ t ∂volume, t ∈ Icc x y → f t ≤ u) : avg (tail f) x y ≤ u := by
  have he := intervalIntegral.integral_mono_ae_restrict hxy.le (subint hf hx hxy.le hy)
    (intervalIntegrable_const (c := u)) ((ae_restrict_iff' measurableSet_Icc).mpr h)
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm] at he
  rw [avg,tail_drop hf hx hxy.le hy,div_le_iff₀ (sub_pos.mpr hxy)]
  exact he

private theorem le_avg (hf : IntervalIntegrable f volume 0 1)
    (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1) {u : ℝ}
    (h : ∀ᵐ t ∂volume, t ∈ Icc x y → u ≤ f t) : u ≤ avg (tail f) x y := by
  have he := intervalIntegral.integral_mono_ae_restrict hxy.le (intervalIntegrable_const (c := u))
    (subint hf hx hxy.le hy) ((ae_restrict_iff' measurableSet_Icc).mpr h)
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm] at he
  rw [avg,tail_drop hf hx hxy.le hy,le_div_iff₀ (sub_pos.mpr hxy)]
  exact he


/-- Local monotone versions suffice. No common representative on all
positive intervals is assumed. -/
structure Rates (b c : ℝ → ℝ) : Prop where
  intB : IntervalIntegrable b volume 0 1
  intC : IntervalIntegrable c volume 0 1
  posB : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ b t
  posC : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ c t
  row_pos : 0 < tail b 0
  initial : tail b 0 < tail c 0
  feasible : ∀ s ∈ Icc (0 : ℝ) 1, tail b s ≤ tail c s
  versions : ∀ x z : ℝ, 0 ≤ x → x < z → z ≤ 1 →
    (∀ t ∈ Icc x z, tail b t < tail c t) →
    ∃ u v : ℝ → ℝ, MonotoneOn u (Icc x z) ∧ AntitoneOn v (Icc x z) ∧
      ∀ᵐ t ∂volume, t ∈ Icc x z → b t = u t ∧ c t = v t

theorem Rates.costs (h : Rates b c) : Costs (tail b) (tail c) := by
  refine ⟨tail_continuous h.intB,tail_continuous h.intC,?_,h.feasible,h.row_pos,h.initial,?_,?_⟩
  · intro t ht
    exact intervalIntegral.integral_nonneg ht.2 fun x hx => h.posB x ⟨ht.1.trans hx.1,hx.2⟩
  · simp [tail]
  intro x y z hx hxy hyz hz hp
  obtain ⟨u,v,hu,hv,he⟩ := h.versions x z hx (hxy.trans hyz) hz hp
  have hy : y ∈ Icc x z := ⟨hxy.le,hyz.le⟩
  have hl : ∀ᵐ t ∂volume, t ∈ Icc x y → b t ≤ u y ∧ v y ≤ c t := by
    apply he.mono
    intro t ht hty
    have htz : t ∈ Icc x z := ⟨hty.1,hty.2.trans hyz.le⟩
    rw [(ht htz).1,(ht htz).2]
    exact ⟨hu htz hy hty.2,hv htz hy hty.2⟩
  have hr : ∀ᵐ t ∂volume, t ∈ Icc y z → u y ≤ b t ∧ c t ≤ v y := by
    apply he.mono
    intro t ht hyt
    have htz : t ∈ Icc x z := ⟨hxy.le.trans hyt.1,hyt.2⟩
    rw [(ht htz).1,(ht htz).2]
    exact ⟨hu hy htz hyt.1,hv hy htz hyt.1⟩
  constructor
  · exact (avg_le h.intB hx hxy (hyz.le.trans hz) (hl.mono fun _ ht hty => (ht hty).1)).trans
      (le_avg h.intB (hx.trans hxy.le) hyz hz (hr.mono fun _ ht hyt => (ht hyt).1))
  · exact (avg_le h.intC (hx.trans hxy.le) hyz hz (hr.mono fun _ ht hyt => (ht hyt).2)).trans
      (le_avg h.intC hx hxy (hyz.le.trans hz) (hl.mono fun _ ht hty => (ht hty).2))


def weighted (c : ℝ → ℝ) (t : ℝ) := c t / (1-t)

theorem Rates.tail_bound (h : Rates b c) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1)
    (hw : IntervalIntegrable (weighted c) volume s 1) :
    tail c s ≤ (1-s) * tail (weighted c) s := by
  unfold tail
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on_of_le_Ioo hs.2.le
    (subint h.intC hs.1 hs.2.le le_rfl) (hw.const_mul _)
  intro t ht
  have hp := h.posC t ⟨hs.1.trans ht.1.le,ht.2.le⟩
  have ht1 := sub_pos.mpr ht.2
  unfold weighted
  rw [← mul_div_assoc,le_div_iff₀ ht1]
  nlinarith [mul_nonneg (sub_nonneg.mpr ht.1.le) hp]

/-- The weighted entropy bound and local monotonicity imply a unique
interior transition for the integral slack. -/
theorem Rates.single_switch (h : Rates b c)
    (hw : ∀ s ∈ Ico (0 : ℝ) 1, IntervalIntegrable (weighted c) volume s 1)
    (he : ∀ s ∈ Ico (0 : ℝ) 1, tail (weighted c) s ≤ 2 * Real.binEntropy ((1-s)/2)) :
    ∃! Q, Q ∈ Ioo (0 : ℝ) 1 ∧ Transition (tail c - tail b) Q := by
  apply h.costs.entropy_switch
  intro s hs
  exact (h.tail_bound hs (hw s hs)).trans (mul_le_mul_of_nonneg_left (he s hs)
    (sub_nonneg.mpr hs.2.le))

end RegularCapacity.Slack
end
