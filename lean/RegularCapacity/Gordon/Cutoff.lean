import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# A decreasing smooth cutoff converging to the strict negative half-line
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Gordon

open Filter Topology Set


def cut (n : ℕ) (x : ℝ) := (1+Real.exp (n*(n*x+1)))⁻¹
def slope (n : ℕ) (x : ℝ) := n^2 * cut n x * (1-cut n x)

theorem cut_range (n : ℕ) (x : ℝ) : cut n x ∈ Icc (0:ℝ) 1 := by
  unfold cut
  exact ⟨by positivity,inv_le_one_of_one_le₀ (le_add_of_nonneg_right (Real.exp_pos _).le)⟩

theorem slope_range (n : ℕ) (x : ℝ) : slope n x ∈ Icc (0:ℝ) (n^2) := by
  obtain ⟨h,h'⟩ := cut_range n x
  have hh := sub_nonneg.mpr h'
  unfold slope
  refine ⟨by positivity,?_⟩
  exact (mul_le_of_le_one_right (by positivity) (sub_le_self _ h)).trans
    (mul_le_of_le_one_right (by positivity) h')

theorem cut_anti (n : ℕ) : Antitone (cut n) := by
  intro x y h
  exact inv_anti₀ (by positivity) (add_le_add_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left h
      (Nat.cast_nonneg n)) _) (Nat.cast_nonneg n))) 1)

theorem cut_deriv (n : ℕ) (x : ℝ) : HasDerivAt (cut n) (-slope n x) x := by
  have h := (((((hasDerivAt_id' x).const_mul (n:ℝ)).add_const 1).const_mul
    (n:ℝ)).exp.const_add 1).inv (by dsimp; positivity)
  convert h using 1
  · rfl
  unfold slope cut
  field_simp
  ring

theorem cut_cont (n : ℕ) : Continuous (cut n) :=
  continuous_iff_continuousAt.mpr fun x => (cut_deriv n x).continuousAt

theorem slope_cont (n : ℕ) : Continuous (slope n) :=
  (continuous_const.mul (cut_cont n)).mul (continuous_const.sub (cut_cont n))

theorem cut_limit (x : ℝ) :
    Tendsto (fun n => cut n x) atTop (𝓝 (if x < 0 then 1 else 0)) := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  split_ifs with h
  · have hs : Tendsto (fun n : ℕ => (n:ℝ)*(n*x+1)) atTop atBot := by
      apply tendsto_atBot_mono' _ _ (show Tendsto (fun n : ℕ => -(n:ℝ)) atTop atBot from tendsto_neg_atTop_atBot.comp hn)
      filter_upwards [hn.eventually (eventually_ge_atTop (2/(-x)))] with n hn'
      have hm := (div_le_iff₀ (neg_pos.mpr h)).mp hn'
      rw [← mul_neg_one (n:ℝ)]
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    simpa only [cut,Function.comp_apply,add_zero,inv_one] using
      (((Real.tendsto_exp_atBot.comp hs).const_add (1:ℝ)).inv₀ (by norm_num))
  have hs : Tendsto (fun n : ℕ => (n:ℝ)*(n*x+1)) atTop atTop := by
    apply tendsto_atTop_mono' _ _ hn
    exact Eventually.of_forall fun n => le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (not_lt.mp h)))
  exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1
    (Real.tendsto_exp_atTop.comp hs))

end RegularCapacity.Gordon
end
