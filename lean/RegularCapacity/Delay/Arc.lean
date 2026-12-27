import RegularCapacity.Columns.Concavity
import RegularCapacity.Columns.Tent
import RegularCapacity.Positive.Budget
import RegularCapacity.Retiming.Splice

/-!
# A column path with part of its mass frozen at the terminal law
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Delay

open MeasureTheory Filter Topology Set
open Columns Projection
open scoped Real
variable {a b r s t q : ℝ} {P Q R : Columns.Path}

def orig (q t : ℝ) := (t-(1-q))/q
def moved (q s : ℝ) := 1-q + q*s

theorem orig_range (hq : q ∈ Ioo (0:ℝ) 1) (ht : t ∈ Icc (1-q) 1) :
    orig q t ∈ Icc (0:ℝ) 1 :=
  ⟨div_nonneg (sub_nonneg.mpr ht.1) hq.1.le,(div_le_one hq.1).mpr (by linarith [ht.2])⟩

theorem moved_range (hq : q ∈ Ioo (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) :
    moved q s ∈ Icc (1-q) 1 := by
  refine ⟨le_add_of_nonneg_right (mul_nonneg hq.1.le hs.1),?_⟩
  rw [moved]
  linarith only [mul_le_mul_of_nonneg_left hs.2 hq.1.le]

theorem back (hq : 0 < q) (s : ℝ) : orig q (moved q s) = s := by
  rw [orig,moved,add_sub_cancel_left,mul_div_cancel_left₀ _ hq.ne']

theorem first (q : ℝ) : orig q (1-q) = 0 := by rw [orig,sub_self,zero_div]

theorem last (hq : 0 < q) : orig q 1 = 1 := by
  rw [orig,sub_sub_cancel,div_self hq.ne']

theorem change (hq : 0 < q) (hab : a ≤ b) (f : ℝ → ℝ) :
    (∫ r in Ioc a b, f (orig q r)) = q * ∫ r in Ioc (orig q a) (orig q b), f r := by
  have he : orig q a ≤ orig q b :=
    div_le_div_of_nonneg_right (by linarith only [hab]) hq.le
  rw [← intervalIntegral.integral_of_le hab,← intervalIntegral.integral_of_le he]
  unfold orig
  rw [intervalIntegral.integral_comp_sub_right (fun z => f (z / q)) (1-q),
    intervalIntegral.integral_comp_div f hq.ne',smul_eq_mul]

def frozen (P : Columns.Path) (hq : q ∈ Ioo (0:ℝ) 1) : Columns.Path where
  state r := (P.state 1).mix (P.state (orig q r)) (Ioo_subset_Icc_self hq)
  rate r := P.rate (orig q r)
  continuous f hf := by
    have hc : Continuous (orig q) := by unfold orig;fun_prop
    simp only [Law.mix_eval _ _ _ hf]
    exact continuous_const.add (continuous_const.mul ((P.continuous f hf).comp hc))
  measurable f hf := (P.measurable f hf).comp (by unfold orig;fun_prop)

theorem frozen_start (hp : Full P) (hq : q ∈ Ioo (0:ℝ) 1) :
    ((frozen P hq).state (1-q)).moment = 1-q := by
  simp only [frozen,first,Law.moment,
    Law.mix_eval _ _ _ (show Continuous (fun z : ℝ => z^2) by fun_prop)]
  change (1-q)*(P.state 1).moment + q*(P.state 0).moment = _
  rw [hp.moment ⟨zero_le_one,le_rfl⟩,hp.2,mul_zero,add_zero,mul_one]

theorem frozen_evolves (hp : Full P) (hq : q ∈ Ioo (0:ℝ) 1) :
    Evolves (frozen P hq) 1 (1-q) 1 := by
  intro T t ht
  have he := (full_iff.mp hp).1 T _ (orig_range hq ht)
  simp only [frozen,Law.mix_eval _ _ _ T.cont,first]
  rw [change hq.1 ht.1 (fun s => (P.rate s).eval T.dd),first]
  linear_combination q * he

theorem overlap_lower (P : Columns.Path) (hq : q ∈ Ioo (0:ℝ) 1) (t : ℝ) :
    q * P.h (orig q t)^2 ≤ (frozen P hq).h t ^ 2 := by
  apply (formula _ _).2
  rintro _ ⟨z,hz,rfl⟩
  have hh := trial_bound (P.state (orig q t)).μ (P.rate (orig q t)).μ hz
  obtain ⟨hf,c,hc,C,hb⟩ := hz
  have h₁ : 0 ≤ (P.state 1).eval z := integral_nonneg (fun x => hc.le.trans (hb x).1)
  have h₂ : 0 ≤ (P.rate (orig q t)).eval (fun x => (z x)⁻¹) :=
    integral_nonneg fun x => inv_nonneg.mpr (hc.le.trans (hb x).1)
  change _ ≤ ((P.state 1).mix (P.state (orig q t)) (Ioo_subset_Icc_self hq)).eval z *
    (P.rate (orig q t)).eval (fun x => (z x)⁻¹)
  rw [Law.mix_eval _ _ _ hf,add_mul,mul_assoc q]
  exact le_add_of_nonneg_of_le (mul_nonneg (mul_nonneg (sub_nonneg.mpr hq.2.le) h₁) h₂)
    (mul_le_mul_of_nonneg_left hh hq.1.le)

end RegularCapacity.Delay
end

/-!
# Capacity kept on every delayed suffix and a strictly positive reserve
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Delay

open MeasureTheory Filter Topology Set
open Columns Projection
open scoped Real
variable {a b r s t q : ℝ} {P Q R : Columns.Path}

theorem lifting (hp : Full P) (hq : q ∈ Ioo (0:ℝ) 1) :
    ∃ R, Full R ∧ ∀ t, 1-q ≤ t → q * P.h (orig q t)^2 ≤ R.h t ^ 2 := by
  obtain ⟨U,hu,h₀,hm⟩ := prefix_exists _ (frozen_start hp hq)
  have he : 1-q ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hq.2.le,sub_le_self _ hq.1.le⟩
  refine ⟨Columns.join hm,hm.full he hu h₀ (frozen_evolves hp hq).symm,fun t ht => ?_⟩
  rw [hm.after ht]
  exact (overlap_lower P hq t).trans
    (pow_le_pow_left₀ ((frozen P hq).range t).1 ((frozen P hq).increases t) 2)

theorem after (hq : q ∈ Ioo (0:ℝ) 1) (h : ∀ t, 1-q ≤ t → q * P.h (orig q t)^2 ≤ R.h t ^ 2)
    (hs : s ∈ Icc (0:ℝ) 1) :
    q^2 * capacityAt P.h s ≤ capacityAt R.h (moved q s) := by
  have hr := moved_range hq hs
  have he := change hq.1 hr.2 (fun z => P.h z ^ 2)
  rw [back hq.1,last hq.1] at he
  rw [sq,mul_assoc,capacityAt,← he,← integral_const_mul]
  refine integral_mono_of_nonneg
    (Eventually.of_forall fun t => mul_nonneg hq.1.le (sq_nonneg _))
    (R.integrable_sq _ _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact h t (hr.1.trans ht.1.le)

def Covers (q : ℝ) (P R : Columns.Path) :=
  Full R ∧
  (∀ r ∈ Icc (0:ℝ) 1, (1-q)^2 * (1-r)^2/10 ≤ capacityAt R.h r) ∧
  ∀ s ∈ Icc (0:ℝ) 1, ∀ r ∈ Icc (0:ℝ) (moved q s),
    q ^ 4 * capacityAt P.h s + (1-q)^2 * (1-r)^2/10 ≤ capacityAt R.h r

theorem delay (hp : Full P) (hq : q ∈ Ioo (0:ℝ) 1) : ∃ R, Covers q P R := by
  obtain ⟨Q,hQ,hh⟩ := lifting hp hq
  have he := Ioo_subset_Icc_self hq
  let U := RegularCapacity.Positive.examplePath
  have hm (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
      q^2 * capacityAt Q.h r + (1-q)^2 * (1-r)^2/10 ≤ capacityAt (U.mix Q he).h r := by
    apply le_trans _ (U.mix_capacity he Q r)
    rw [add_comm,mul_div_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left (RegularCapacity.Positive.budget hr)
      (sq_nonneg _)) le_rfl
  refine ⟨U.mix Q he,Full.mix he RegularCapacity.Positive.example_full hQ,
    fun r hr => ?_,fun s hs r hr => ?_⟩
  · exact (le_add_of_nonneg_left (mul_nonneg (sq_nonneg _)
      (integral_nonneg fun _ => sq_nonneg _))).trans (hm r hr)
  have h₁ := (moved_range hq hs).2
  refine le_trans (add_le_add ?_ le_rfl) (hm r ⟨hr.1,hr.2.trans h₁⟩)
  rw [Retiming.split_at Q hr.2 h₁,show q^4 = q^2*q^2 by ring,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((after hq hh hs).trans
    (le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _))) (sq_nonneg _)

theorem Covers.initial (h : Covers q P R) (hq : q ∈ Ioo (0:ℝ) 1) :
    q ^ 4 * capacityAt P.h 0 ≤ capacityAt R.h 0 := by
  have he : 0 ≤ moved q 0 := by rw [moved,mul_zero,add_zero];exact sub_nonneg.mpr hq.2.le
  exact (le_add_of_nonneg_right (by positivity)).trans (h.2.2 0 ⟨le_rfl,zero_le_one⟩
    0 ⟨le_rfl,he⟩)

end RegularCapacity.Delay
end
