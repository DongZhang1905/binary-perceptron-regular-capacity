import RegularCapacity.Obstruction.Experiment

/-!
# Constants in the exponential obstruction
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Obstruction

open Matrix MeasureTheory Filter Topology
open Spectral

variable {m n a L b : ℝ}

def rate (a b : ℝ) := min (b^2/(1+2/a)) (b^2*Real.log 2)

theorem rate_pos (ha : 0 < a) (hb : 0 < b) : 0 < rate a b := by
  have : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold rate
  positivity

theorem modulus_sq (ha : 0 < a) (hm : 0 < m) (hn : 0 < n) (h : a/2 ≤ m/n)
    (L : ℝ) : modulus m n L ^ 2 ≤ 2*(1+2/a)*(1+L^2) := by
  have he : (√n/√m)^2 ≤ 2/a := by
    rw [div_pow,Real.sq_sqrt hn.le,Real.sq_sqrt hm.le,div_le_div_iff₀ hm ha]
    linarith [(le_div_iff₀ hn).1 h]
  have hp := mul_nonneg (by positivity : 0 ≤ 2/a) (sq_nonneg L)
  unfold modulus
  nlinarith [sq_nonneg (L-√n/√m)]

theorem narrow_tail (ha : 0 < a) (hm : 0 < m) (hn : 0 < n) (h : a/2 ≤ m/n)
    (hl : 0 ≤ L) (b : ℝ) :
    tail (2*b*√n/modulus m n L) ≤ 2*Real.exp (-(rate a b*n/(1+L^2))) := by
  have hk := modulus_pos hm hn hl
  have hh := modulus_sq ha hm hn h L
  have hr : rate a b*n/(1+L^2) ≤ b^2/(1+2/a)*n/(1+L^2) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _) hn.le)
      (by positivity)
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (hr.trans ?_))) (by norm_num)
  rw [div_pow,mul_pow,Real.sq_sqrt hn.le]
  field_simp
  field_simp at hh
  nlinarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg b)]

theorem large_tail (hn : 0 < n) (hb : 0 < b) (h : b < L/√n) (a : ℝ) :
    1 ≤ 2*Real.exp (-(rate a b*n/(1+L^2))) := by
  have hh := (lt_div_iff₀ (Real.sqrt_pos.2 hn)).1 h
  have hi := pow_le_pow_left₀ (by positivity) hh.le 2
  rw [mul_pow,Real.sq_sqrt hn.le] at hi
  have he : rate a b*n/(1+L^2) ≤ Real.log 2 := by
    rw [div_le_iff₀ (by positivity : 0 < 1+L^2)]
    apply (mul_le_mul_of_nonneg_right (min_le_right _ _) hn.le).trans
    nlinarith [mul_le_mul_of_nonneg_right hi (Real.log_pos (by norm_num : (1:ℝ) < 2)).le,
      Real.log_pos (by norm_num : (1:ℝ) < 2)]
  have h1 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg he)) (by norm_num : (0:ℝ) ≤ 2)
  rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ) < 2)] at h1
  exact le_trans (by norm_num) h1

end RegularCapacity.Obstruction
end
