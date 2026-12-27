import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
# Relative approximation of the Gaussian weight by rational powers
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.NormalGrid

open Set
open Real
variable {x y r t u b h : ℝ} {k m : ℕ}

theorem one_factor (hu' : u ≤ 1) :
    (1-u^2)*exp (-u) ≤ 1-u ∧ 1-u ≤ exp (-u) := by
  constructor
  · rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos u)]
    have hl := mul_le_mul_of_nonneg_left (add_one_le_exp u) (sub_nonneg.mpr hu')
    linarith only [hl]
  linarith only [add_one_le_exp (-u)]

theorem relative (hk : 0 < k) (ht : 0 ≤ t) (hu : t ≤ k) :
    (1-t^2/k)*exp (-t) ≤ (1-t/k)^k ∧ (1-t/k)^k ≤ exp (-t) := by
  have hkp : (0:ℝ) < k := by exact_mod_cast hk
  have hb : t/k ≤ 1 := (div_le_one hkp).mpr hu
  have hv := div_nonneg ht hkp.le
  obtain ⟨h₁,h₂⟩ := one_factor hb
  have he : exp (-(t/k))^k = exp (-t) := by
    rw [← exp_nat_mul,mul_neg,mul_div_cancel₀ _ hkp.ne']
  have hn : 0 ≤ 1-(t/k)^2 := sub_nonneg.mpr (pow_le_one₀ hv hb)
  refine ⟨?_,(pow_le_pow_left₀ (sub_nonneg.mpr hb) h₂ k).trans_eq he⟩
  have hs := pow_le_pow_left₀ (mul_nonneg hn (exp_pos _).le) h₁ k
  rw [mul_pow,he] at hs
  have hh := one_add_mul_le_pow (show -2 ≤ -((t/k)^2) by linarith only [hn]) k
  apply le_trans _ hs
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  rw [sub_eq_add_neg 1 ((t/k)^2)]
  refine le_trans ?_ hh
  apply le_of_eq
  field_simp
  ring

end RegularCapacity.NormalGrid
end

/-!
# Pointwise weight bounds on an entire bin
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.NormalGrid

open Set
open Real
variable {x y r t u b h : ℝ} {k m : ℕ}

def profile (x : ℝ) := exp (-(x^2/2))

def weight (k : ℕ) (x : ℝ) := (1 - x^2/2/k)^k

theorem shift {d : ℝ} (h : 0 ≤ d) (hs : d ≤ b) :
    (1-b)*exp (-t) ≤ exp (-(t+d)) ∧ exp (-(t+d)) ≤ exp (-t) := by
  constructor
  · rw [neg_add,exp_add,mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith only [add_one_le_exp (-d),hs])
      (exp_pos _).le
  exact exp_le_exp.mpr (by linarith only [h])

theorem point (hk : 0 < k) (hb : b ≤ 1) (hy : y^2/2 ≤ k) (he : (y^2/2)^2/k ≤ b)
    (hl : |x| ≤ |y|) (hd : y^2/2-x^2/2 ≤ b) :
    (1-2*b)*profile x ≤ weight k y ∧ weight k y ≤ profile x := by
  have hi : 0 ≤ y^2/2-x^2/2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg x) hl 2
    rw [sq_abs,sq_abs] at hh
    linarith only [hh]
  have ha := shift (t := x^2/2) hi hd
  rw [add_sub_cancel] at ha
  obtain ⟨hc,hg⟩ := relative hk (by positivity) hy
  refine ⟨?_,hg.trans ha.2⟩
  calc
    _ ≤ (1-b)*((1-b)*profile x) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg b]) (exp_pos _).le
    _ ≤ (1-b)*profile y := mul_le_mul_of_nonneg_left ha.1 (sub_nonneg.mpr hb)
    _ ≤ (1-(y^2/2)^2/k)*profile y := mul_le_mul_of_nonneg_right
      (sub_le_sub_left he _) (exp_pos _).le
    _ ≤ weight k y := hc

theorem cells (hk : 0 < k) (hb : b ≤ 1) (hr : r^2/2 ≤ k) (he : (r^2/2)^2/k ≤ b)
    (hh : h*r ≤ b) (hl : |x| ≤ |y|) (hu : |y| ≤ r) (hw : |x-y| ≤ h) :
    (1-2*b)*profile x ≤ weight k y ∧ weight k y ≤ profile x := by
  have hs : y^2/2 ≤ r^2/2 := by
    have hy := pow_le_pow_left₀ (abs_nonneg y) hu 2
    rw [sq_abs] at hy
    linarith only [hy]
  refine point hk hb (hs.trans hr) (le_trans ?_ he) hl (le_trans ?_ hh)
  · exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hs 2) (by positivity)
  have ha : |y| - |x| ≤ h := by
    rw [abs_sub_comm x y] at hw
    exact (le_abs_self _).trans ((abs_abs_sub_abs_le_abs_sub y x).trans hw)
  have hh₀ := (abs_nonneg _).trans hw
  have hs' := mul_le_mul ha (show |y|+|x| ≤ 2*r by linarith only [hl,hu])
    (by positivity) hh₀
  linarith only [hs',sq_abs x,sq_abs y]

end RegularCapacity.NormalGrid
end
