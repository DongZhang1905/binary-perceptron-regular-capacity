import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# Parameters for the geometric grid and the last interval
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Protection

open Filter Topology Set
open Real (exp log)
open scoped Real
variable {r u x z : ℝ}
variable {k i j n : ℕ}

/-- The fourth root of the inverse grid size keeps the estimates polynomial. -/
def d (x : ℝ) := exp (-log x/4)
def δ (x : ℝ) := (d x)^8
def q (x : ℝ) := exp (-2*log x/x)
def ε (x : ℝ) := 1-q x
def buffer (x : ℝ) := 4*√(log x)*(d x)^4

theorem positive (hx : 16 ≤ x) : 0 < x := by linarith
theorem d_pos (x : ℝ) : 0 < d x := Real.exp_pos _

theorem d_four (hx : 16 ≤ x) : (d x)^4 = 1/x := by
  rw [d,← Real.exp_nat_mul]
  norm_num
  rw [show 4*(-log x/4) = -log x by ring,Real.exp_neg,Real.exp_log (positive hx)]

theorem d_le (hx : 16 ≤ x) : d x ≤ 1/2 := by
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by norm_num : (0:ℝ) ≤ 1/2)
  rw [d_four hx,div_le_iff₀ (positive hx)]
  linarith

theorem delta_pos (x : ℝ) : 0 < δ x := pow_pos (d_pos x) _
theorem delta_lt (hx : 16 ≤ x) : δ x < 1 := by
  have h := d_pos x
  exact pow_lt_one₀ h.le ((d_le hx).trans_lt (by norm_num)) (by decide)

theorem delta_eq (hx : 16 ≤ x) : δ x = 1/x^2 := by
  rw [δ,show (8:ℕ) = 4*2 from rfl,pow_mul,d_four hx,div_pow,one_pow]

theorem logs (hx : 16 ≤ x) : 8/3 ≤ log x ∧ log x ≤ x/5 := by
  have he : log 16 = 4*log 2 := by
    rw [show (16:ℝ) = 2^4 by norm_num,Real.log_pow];norm_num
  have h := Real.log_le_sub_one_of_pos (show 0 < x/16 by have := positive hx;positivity)
  rw [Real.log_div (positive hx).ne' (by norm_num),he] at h
  constructor
  · refine le_trans ?_ (Real.log_le_log (by norm_num) hx)
    linarith [Real.log_two_gt_d9]
  linarith [Real.log_two_lt_d9]

theorem log_pos (hx : 16 ≤ x) : 0 < log x := lt_of_lt_of_le (by norm_num) (logs hx).1

theorem root_lb (hx : 16 ≤ x) : 8/5 ≤ √(log x) := by
  exact Real.le_sqrt_of_sq_le (by linarith [(logs hx).1])

theorem q_pos (x : ℝ) : 0 < q x := Real.exp_pos _

theorem q_lt (hx : 16 ≤ x) : q x < 1 := by
  rw [q,Real.exp_lt_one_iff]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (log_pos hx)) (positive hx)

theorem eps_pos (hx : 16 ≤ x) : 0 < ε x := sub_pos.mpr (q_lt hx)

theorem eps_upper (x : ℝ) : ε x ≤ 2*log x/x := by
  unfold ε q
  rw [neg_mul,neg_div]
  linarith only [Real.add_one_le_exp (-(2*log x/x))]

theorem quadratic_exp (hu : u ∈ Icc (0:ℝ) (1/5)) :
    3/2*u ≤ 1 - exp (-(2*u)) := by
  have hp : 0 < 1+u := by linarith [hu.1]
  have he : (1+u)^2 ≤ exp (2*u) := by
    rw [two_mul,Real.exp_add,← sq]
    apply pow_le_pow_left₀ hp.le
    rw [add_comm];exact Real.add_one_le_exp _
  have hz : u^2 ≤ (1/5:ℝ)^2 := pow_le_pow_left₀ hu.1 hu.2 2
  have hm : 0 ≤ u * (1/2-2*u-3/2*u^2) :=
    mul_nonneg hu.1 (by linarith only [hz,hu.2])
  rw [Real.exp_neg,le_sub_comm]
  apply (inv_anti₀ (by positivity) he).trans
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  linarith only [hm]

theorem eps_lower (hx : 16 ≤ x) : 4*(d x)^4 ≤ ε x := by
  have hp := positive hx
  have hu := quadratic_exp (u := log x/x)
    ⟨div_nonneg (log_pos hx).le hp.le,(div_le_iff₀ hp).mpr (by linarith [(logs hx).2])⟩
  rw [← mul_div_assoc,← mul_div_assoc,← neg_div,← neg_mul] at hu
  rw [ε,q,d_four hx,← mul_div_assoc]
  exact le_trans (div_le_div_of_nonneg_right (by linarith [(logs hx).1]) hp.le) hu

theorem buffer_eq (hx : 16 ≤ x) : buffer x = 4*√(log x)/x := by
  rw [buffer,d_four hx];ring

theorem buffer_pos (hx : 16 ≤ x) : 0 < buffer x := by
  have := log_pos hx
  have := d_pos x
  unfold buffer
  positivity

end RegularCapacity.Protection
end

/-!
# A deterministic level for each of the final Brownian increments
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Protection

open Filter Topology Set
open Real (exp log)
open scoped Real
variable {r u x z : ℝ}
variable {k i j n : ℕ}

def p (k : ℕ) := ((1:ℝ)/7)^k
def width (x : ℝ) (k : ℕ) := (d x)^4 * p k
def atTime (x : ℝ) (k : ℕ) := 1 - width x k ^ 2
def cutoff (x : ℝ) (k : ℕ) := (10/3 + (k:ℝ)/2) * √(log x)
def level (x : ℝ) (k : ℕ) := width x k * cutoff x k

theorem p_pos (k : ℕ) : 0 < p k := by unfold p;positivity

theorem p_step (k : ℕ) : p (k+1) = p k / 7 := by unfold p;rw [pow_succ];ring

theorem width_pos (x : ℝ) (k : ℕ) : 0 < width x k := mul_pos (pow_pos (d_pos x) _) (p_pos k)

theorem width_step (x : ℝ) (k : ℕ) : width x (k+1) = width x k / 7 := by
  rw [width,width,p_step];ring

theorem first (x : ℝ) : atTime x 0 = 1-δ x := by
  simp only [atTime,width,p,pow_zero,mul_one,δ,← pow_mul]

theorem later (x : ℝ) : Monotone (atTime x) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [atTime,atTime,width_step]
  have h := width_pos x k
  gcongr
  linarith

theorem time_range (hx : 16 ≤ x) (k : ℕ) : atTime x k ∈ Icc (0:ℝ) 1 :=
  ⟨(show 0 ≤ atTime x 0 by rw [first];exact sub_nonneg.mpr (delta_lt hx).le).trans
    (later x (Nat.zero_le _)),sub_le_self _ (sq_nonneg _)⟩

theorem time_left (x : ℝ) (k : ℕ) : 1 - atTime x k = width x k ^ 2 := sub_sub_cancel _ _

theorem cutoff_lb (hx : 16 ≤ x) (k : ℕ) : 16/3 ≤ cutoff x k := by
  have hb : (10:ℝ)/3 ≤ 10/3+(k:ℝ)/2 := le_add_of_nonneg_right (by positivity)
  have h := mul_le_mul hb (root_lb hx) (by norm_num) (by positivity)
  exact le_trans (by norm_num) h

theorem cutoff_pos (hx : 16 ≤ x) (k : ℕ) : 0 < cutoff x k :=
  lt_of_lt_of_le (by norm_num) (cutoff_lb hx k)

theorem exponent (hx : 16 ≤ x) (k : ℕ) :
    (11+3*(k:ℝ))*log x ≤ cutoff x k ^ 2 := by
  rw [cutoff,mul_pow,Real.sq_sqrt (log_pos hx).le]
  apply mul_le_mul_of_nonneg_right _ (log_pos hx).le
  nlinarith [sq_nonneg (k:ℝ)]

theorem decay (hx : 16 ≤ x) (k : ℕ) :
    exp (-(cutoff x k ^ 2)/4) ≤ d x ^ 11 * p k := by
  have hu : d x ^ 3 ≤ 1/7 := (pow_le_pow_left₀ (d_pos x).le (d_le hx) 3).trans (by norm_num)
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (pow_nonneg (d_pos x).le _) hu k)
    (show 0 ≤ d x ^ 11 from pow_nonneg (d_pos x).le _))
  rw [d,← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,
    Real.exp_le_exp]
  push_cast
  linarith only [exponent hx k]

end RegularCapacity.Protection
end

/-!
# Telescoping deterministic and excess costs
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Protection

open Filter Topology Set
open Real (exp log)
open scoped Real
variable {r u x z : ℝ}
variable {k i j n : ℕ}

/-- Remaining deterministic levels at the start of interval k. -/
def bulk (x : ℝ) (k : ℕ) :=
  width x k * √(log x) * (287/72 + 7*(k:ℝ)/12)

/-- Bound for the sum of the norms of all remaining excesses. -/
def extra (x : ℝ) (k : ℕ) :=
  49/48 * (9/64) * d x ^ 15 * p k ^ 2

def slack (x : ℝ) (k : ℕ) := bulk x k + extra x k

theorem bulk_step (x : ℝ) (k : ℕ) : bulk x k = level x k + bulk x (k+1) := by
  rw [bulk,level,cutoff,bulk,width_step,Nat.cast_succ];ring

theorem extra_step (x : ℝ) (k : ℕ) :
    extra x k = 9/64 * d x ^ 15 * p k ^ 2 + extra x (k+1) := by
  rw [extra,extra,p_step];ring

theorem extra_pos (x : ℝ) (k : ℕ) : 0 < extra x k := by
  have := d_pos x
  have := p_pos k
  unfold extra;positivity

theorem slack_pos (x : ℝ) (k : ℕ) : 0 < slack x k := by
  have := width_pos x k
  exact add_pos_of_nonneg_of_pos (by unfold bulk;positivity) (extra_pos x k)

theorem loss (hx : 16 ≤ x) (k : ℕ) :
    3*width x k/(4*cutoff x k) * exp (-(cutoff x k ^ 2)/4) + extra x (k+1)
      ≤ extra x k := by
  have hw := width_pos x k
  have hc := cutoff_pos hx k
  rw [extra_step x k]
  apply add_le_add_left
  have hu : 3*width x k/(4*cutoff x k) ≤ 9/64*width x k := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (cutoff_lb hx k) hw.le]
  refine (mul_le_mul hu (decay hx k) (by positivity) (by positivity)).trans_eq ?_
  rw [width];ring

theorem extra_late (hx : 16 ≤ x) (k : ℕ) :
    extra x k ≤ 2/9 * ε x * (width x (k+1))^2 := by
  have hd := d_pos x
  have h := pow_le_pow_left₀ hd.le (d_le hx) 3
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (eps_lower hx) (by norm_num : (0:ℝ) ≤ 2/9))
    (sq_nonneg (width x (k+1))))
  rw [extra,width_step,width]
  have hh := mul_le_mul_of_nonneg_right h (show 0 ≤ d x ^ 12 * p k ^ 2 by positivity)
  linarith only [hh,show 0 ≤ d x ^ 12 * p k ^ 2 by positivity]

theorem extra_early (hx : 16 ≤ x) :
    extra x 0 ≤ ε x * δ x * d x ^ 2 / 40 := by
  have hd := d_pos x
  refine le_trans ?_ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (eps_lower hx) (delta_pos x).le) (sq_nonneg _))
    (by norm_num : (0:ℝ) ≤ 40))
  rw [extra,p,pow_zero,δ]
  linarith only [mul_le_mul_of_nonneg_right (d_le hx)
      (show 0 ≤ d x ^ 14 by positivity),pow_nonneg hd.le 14]

theorem total (hx : 16 ≤ x) : slack x 0 ≤ buffer x := by
  have hd := d_pos x
  have h := pow_le_pow_left₀ hd.le (d_le hx) 11
  rw [slack,bulk,width,extra,p,pow_zero,Nat.cast_zero,buffer]
  have hv := show 0 ≤ d x ^ 4 by positivity
  linarith only [mul_le_mul_of_nonneg_right h hv,
    mul_le_mul_of_nonneg_right (root_lb hx) hv,hv]

end RegularCapacity.Protection
end

/-!
# The exact loss factor and the column reserve needed for protection
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Protection

open Filter Topology Set
open Real (exp log)
open scoped Real
variable {r u x z : ℝ}
variable {k i j n : ℕ}

def denom (x : ℝ) := (1+√2*buffer x)^2
def adjusted (x a : ℝ) := q x ^ 4 / denom x * a

theorem denom_lower (hx : 16 ≤ x) : 1+d x ^ 4 ≤ denom x := by
  have hb := buffer_pos hx
  have he : 1 ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hm := mul_le_mul_of_nonneg_right (root_lb hx) (pow_nonneg (d_pos x).le 4)
  have hz : d x ^ 4 ≤ √2*buffer x := by
    apply le_trans _ (le_mul_of_one_le_left hb.le he)
    rw [buffer]
    linarith only [hm,pow_nonneg (d_pos x).le 4]
  rw [denom]
  linarith only [hz,sq_nonneg (√2*buffer x),pow_nonneg (d_pos x).le 4]

theorem denom_one (hx : 16 ≤ x) : 1 ≤ denom x :=
  (le_add_of_nonneg_right (pow_nonneg (d_pos x).le _)).trans (denom_lower hx)

theorem denom_pos (hx : 16 ≤ x) : 0 < denom x := zero_lt_one.trans_le (denom_one hx)

theorem reduced_factor (hx : 16 ≤ x) : q x ^ 4 / denom x ≤ 1 := by
  rw [div_le_one (denom_pos hx)]
  exact (pow_le_one₀ (q_pos x).le (q_lt hx).le).trans (denom_one hx)

variable {a b U V C : ℝ}

theorem adj_pos (hx : 16 ≤ x) (ha : 0 < a) : 0 < adjusted x a :=
  mul_pos (div_pos (pow_pos (q_pos x) _) (denom_pos hx)) ha

theorem adj_le (hx : 16 ≤ x) (ha : 0 ≤ a) : adjusted x a ≤ a :=
  mul_le_of_le_one_left ha (reduced_factor hx)

theorem adj_mul (hx : 16 ≤ x) (a : ℝ) :
    adjusted x a * denom x = q x ^ 4 * a := by
  rw [adjusted,mul_right_comm,div_mul_cancel₀ _ (denom_pos hx).ne']

theorem adm_total (hx : 16 ≤ x) (ha : 0 < a) (hu : 0 ≤ U)
    (hc : a/2 ≤ C) (he : a*U^2 ≤ C) :
    adjusted x a * (U+buffer x)^2 ≤ q x ^ 4 * C := by
  have hb := buffer_pos hx
  have hC : 0 ≤ C := by linarith
  have hs : √a * U ≤ √C := by
    apply Real.le_sqrt_of_sq_le
    rwa [mul_pow,Real.sq_sqrt ha.le]
  have ht : √a ≤ √2 * √C := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hh : √a * (U+buffer x) ≤ (1+√2*buffer x) * √C := by
    linarith only [hs,mul_le_mul_of_nonneg_right ht hb.le]
  have hm := pow_le_pow_left₀ (by positivity) hh 2
  rw [mul_pow,Real.sq_sqrt ha.le,mul_pow,Real.sq_sqrt hC,← denom] at hm
  rw [adjusted,mul_assoc]
  apply (mul_le_mul_of_nonneg_left hm
    (div_nonneg (pow_nonneg (q_pos x).le 4) (denom_pos hx).le)).trans_eq
  rw [← mul_assoc,div_mul_cancel₀ _ (denom_pos hx).ne']

theorem combine (hx : 16 ≤ x) (hu : 0 ≤ U) (hv : 0 ≤ V) (_hb : 0 ≤ b)
    (he : V ≤ b * d x ^ 2 / 40) :
    (U+V)^2 ≤ denom x * U^2 + b^2/20 := by
  refine (pow_le_pow_left₀ (add_nonneg hu hv) (add_le_add le_rfl he) 2).trans ?_
  have hd := d_pos x
  have hh := mul_le_mul_of_nonneg_left (pow_le_one₀ hd.le
    ((d_le hx).trans (by norm_num)) (n := 4)) (sq_nonneg b)
  linarith only [sq_nonneg (d x^2*U-b/40),hh,sq_nonneg b,
    mul_le_mul_of_nonneg_right (denom_lower hx) (sq_nonneg U)]

theorem early (hx : 16 ≤ x) (ha : 0 < a) (ha' : a ≤ 2) (hu : 0 ≤ U) (hv : 0 ≤ V)
    (he : V ≤ extra x 0) (h : a*U^2 ≤ C) (hr : δ x ≤ r) :
    adjusted x a * (U+V)^2 ≤ q x ^ 4 * C + (ε x)^2 * r^2/10 := by
  have hr' := (delta_pos x).le.trans hr
  have hh : V ≤ ε x * r * d x ^ 2 / 40 := by
    apply (he.trans (extra_early hx)).trans
    have := eps_pos hx
    gcongr
  apply (mul_le_mul_of_nonneg_left (combine hx hu hv (mul_nonneg (eps_pos hx).le hr') hh)
    (adj_pos hx ha).le).trans
  rw [mul_add,← mul_assoc,adj_mul hx,mul_assoc,mul_pow (ε x) r]
  exact add_le_add (mul_le_mul_of_nonneg_left h (by positivity)) (by
    linarith only [mul_le_mul_of_nonneg_right ((adj_le hx ha.le).trans ha')
      (mul_nonneg (sq_nonneg (ε x)) (sq_nonneg r))])

theorem late (hx : 16 ≤ x) (ha : 0 < a) (ha' : a ≤ 2)
    (hv : 0 ≤ V) (he : V ≤ 2/9 * ε x * r) :
    adjusted x a * V^2 ≤ (ε x)^2 * r^2/10 := by
  apply (mul_le_mul ((adj_le hx ha.le).trans ha') (pow_le_pow_left₀ hv he 2)
    (sq_nonneg _) (by norm_num)).trans
  linarith only [mul_nonneg (sq_nonneg (ε x)) (sq_nonneg r)]

end RegularCapacity.Protection
end
