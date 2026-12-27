import RegularCapacity.NormalGrid.Scale

/-!
# The rational alphabet, its probabilities and the common normalizer
-/
set_option autoImplicit false
section
namespace RegularCapacity.NormalGrid

open Set
variable {m i j : ℕ} {x : ℝ}

abbrev Symbol (m : ℕ) := Option (Bin m)

def value (m : ℕ) : Symbol m → ℚ
  | none => 0
  | some j => representative m j

def total (m : ℕ) : ℚ := ∑ j : Bin m, power m j

def factor (m : ℕ) : ℚ := 1+4*buffer m

def prob (m : ℕ) : Symbol m → ℚ
  | none => 1-1/factor m
  | some j => power m j / (factor m * total m)

end RegularCapacity.NormalGrid
end

/-!
# Every bin is controlled before normalization
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.NormalGrid

open Set
variable {m i j : ℕ} {x : ℝ}

theorem power_eq (m : ℕ) (j : Bin m) :
    (power m j : ℝ) = weight (degree m) (representative m j) := by
  unfold power weight
  push_cast
  rfl

theorem factor_eq (m : ℕ) : (factor m : ℝ) = 1+4*(buffer m:ℝ) := by simp [factor]

theorem counts (hm : 0 < m) (j : Bin m) (hx : x ∈ region m j) :
    (1-2*(buffer m:ℝ))*profile x ≤ power m j ∧ (power m j:ℝ) ≤ profile x := by
  rw [power_eq]
  exact cells (by unfold degree;positivity) ((small hm).trans (by norm_num))
    (degree_bounds hm).1 (degree_bounds hm).2 (ratio hm).le
    (distance hm hx).1 (rep_mem hm j) (distance hm hx).2

theorem power_pos (hm : 0 < m) (j : Bin m) : (0:ℝ) < power m j := by
  have hx : boundary m (j.val+1) ∈ region m j :=
    ⟨bd_mono hm (Nat.lt_succ_self _),le_rfl⟩
  exact lt_of_lt_of_le (mul_pos (by linarith only [small hm])
    (Real.exp_pos _)) (counts hm j hx).1

theorem sum_eq (m : ℕ) : (total m:ℝ) = ∑ j : Bin m, (power m j:ℝ) := by
  simp [total]

theorem total_pos (hm : 0 < m) : (0:ℝ) < total m := by
  rw [sum_eq]
  have hn : 0 < 2*size m := by rw [count]; positivity
  let j : Bin m := ⟨0,hn⟩
  exact (power_pos hm j).trans_le
    (Finset.single_le_sum (fun i _ => (power_pos hm i).le) (Finset.mem_univ j))

theorem factor_pos (hm : 0 < m) : (0:ℝ) < factor m := by
  rw [factor_eq]
  have := buffer_pos hm
  positivity

theorem total_prob (hm : 0 < m) : ∑ j : Symbol m, prob m j = 1 := by
  have h : 0 < total m := by exact_mod_cast total_pos hm
  have f : 0 < factor m := by exact_mod_cast factor_pos hm
  rw [Fintype.sum_option]
  change 1-1/factor m + (∑ j, power m j/(factor m * total m)) = 1
  simp only [div_eq_mul_inv,← Finset.sum_mul]
  change 1-1*(factor m)⁻¹+total m*(factor m*total m)⁻¹ = 1
  field_simp
  ring

end RegularCapacity.NormalGrid
end

/-!
# Allocation and quadratic error budgets
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.NormalGrid

open Set
variable {m i j : ℕ} {x : ℝ}

theorem padding (hm : 0 < m) :
    1 ≤ (factor m:ℝ)*(1-2*buffer m)*(1-buffer m) := by
  rw [factor_eq]
  have hb := (buffer_pos hm).le
  have hs : (buffer m:ℝ) ≤ 1/12 := (small hm).trans (by norm_num)
  have h₁ := mul_le_mul_of_nonneg_right hs hb
  have h₂ := pow_nonneg hb 3
  linarith only [hb,h₁,h₂]

theorem padding' (_hm : 0 < m) :
    (1-6*(buffer m:ℝ)) * factor m ≤ 1-2*(buffer m:ℝ) := by
  rw [factor_eq]
  linarith only [sq_nonneg (buffer m:ℝ)]

theorem allowance (hm : 0 < m) :
    (gap m:ℝ)^2 + 2*(6*(buffer m:ℝ))*(1+(gap m:ℝ)^2) + 96/(rad m:ℝ)^2 ≤
      (1/(m:ℝ))^2 := by
  have h₁ : (gap m:ℝ)^2 ≤ 1 := (gap_sq hm).trans ((small hm).trans (by norm_num))
  have h₂ := mul_le_mul_of_nonneg_left h₁ (buffer_pos hm).le
  have h₃ := cutoff hm
  have h₄ : (1/(m:ℝ))^2 = 256*(buffer m:ℝ) := by rw [buffer_eq]; ring
  rw [h₄,show (96:ℝ)/(rad m:ℝ)^2 = 96*(1/(rad m:ℝ)^2) by ring]
  linarith only [h₃,h₂,gap_sq hm,buffer_pos hm]

theorem mass_ratio (hm : 0 < m) {a c s : ℝ} (hs : 0 < s) (ha : 0 ≤ a)
    (hc : 0 < c) (hu : c*s ≤ 1)
    (hl : (1-2*(buffer m:ℝ))*(1-buffer m) ≤ c*s)
    (hi : (1-2*(buffer m:ℝ))*a ≤ c*x) (ho : c*x ≤ a) :
    (1-6*(buffer m:ℝ))*a ≤ x/(factor m*s) ∧ x/(factor m*s) ≤ a := by
  have h := factor_pos hm
  have hb : (0:ℝ) ≤ 1-6*(buffer m:ℝ) := by linarith only [small hm]
  constructor
  · rw [le_div_iff₀ (mul_pos h hs)]
    apply le_of_mul_le_mul_left _ hc
    have ht := mul_le_mul_of_nonneg_right hu (mul_nonneg (mul_nonneg hb h.le) ha)
    have hv := mul_le_mul_of_nonneg_right (padding' hm) ha
    linarith only [ht,hv,hi]
  rw [div_le_iff₀ (mul_pos h hs)]
  apply le_of_mul_le_mul_left _ hc
  have ht := mul_le_mul_of_nonneg_right hl (mul_nonneg h.le ha)
  have hv := mul_le_mul_of_nonneg_right (padding hm) ha
  linarith only [ht,hv,ho]

end RegularCapacity.NormalGrid
end

/-!
# A coarse exponential majorant for the fourth moment
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.NormalGrid

open Set
open Real
variable {x y r t u b h : ℝ} {k m : ℕ}

theorem fourth_power (x : ℝ) : x^4 ≤ 24*(exp x + exp (-x)) := by
  have hp : exp |x| ≤ exp x + exp (-x) := by
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx];exact le_add_of_nonneg_right (exp_pos _).le
    rw [abs_of_nonpos hx];exact le_add_of_nonneg_left (exp_pos _).le
  have h := (pow_div_factorial_le_exp |x| (abs_nonneg x) 4).trans hp
  norm_num [Nat.factorial,show |x|^4 = x^4 by
    rw [show (4:ℕ) = 2*2 from rfl,pow_mul,pow_mul,sq_abs]] at h
  linarith only [h]

theorem exp_half : exp (1/2) ≤ 2 := by
  have h := add_one_le_exp (-(1/2))
  rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _)] at h
  linarith only [h]

theorem out_power {r x : ℝ} (hr : 0 < r) (hx : r ≤ |x|) :
    x^2 ≤ 24*(exp x + exp (-x))/r^2 := by
  rw [le_div_iff₀ (by positivity)]
  have hs := pow_le_pow_left₀ hr.le hx 2
  rw [sq_abs] at hs
  exact (mul_le_mul_of_nonneg_left hs (sq_nonneg x)).trans
    (by rw [← pow_add]; exact fourth_power x)

end RegularCapacity.NormalGrid
end
