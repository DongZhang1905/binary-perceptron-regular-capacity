import RegularCapacity.Positive.Predictions

/-!
# Finite corrections and uniform prediction bounds

A partial sum covers the value at its current grid point exactly.
The still unrevealed terms are estimated separately by the triangle
inequality. Independence of those terms is not needed.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Positive

open MeasureTheory Set Filter Topology
open Projection ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {B : NNReal → Ω → ℝ} {F : Information Ω}
variable (H : IsPreBrownianReal B μ)

def partialSum (δ : ℝ) : ℕ → Lp ℝ 2 μ
  | 0 => 0
  | n+1 => partialSum δ n + step H δ n

theorem covers (δ : ℝ) (n : ℕ) :
    ∀ᵐ ω ∂μ, 0 ≤ B (clock n) ω + partialSum H δ n ω := by
  induction n with
  | zero =>
    rw [clock_zero,partialSum]
    filter_upwards [H.eval_zero_ae_eq_zero] with ω h₁
    simp [h₁]
  | succ n ih =>
    rw [partialSum]
    filter_upwards [ih,step_ae H δ n,Lp.coeFn_add (partialSum H δ n) (step H δ n)] with ω hi he hs
    rw [hs,Pi.add_apply,he,pay,increment,Pi.sub_apply]
    linarith [le_max_right (level n/δ) (-(B (clock (n+1)) ω-B (clock n) ω))]

theorem total_norm {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    ‖partialSum H δ n‖ ≤ 2/δ+5*δ^2 := by
  have hs (k) : ‖partialSum H δ k‖ + 2*level k/δ + 5*δ^2*width k ≤ 2/δ+5*δ^2 := by
    induction k with
    | zero => norm_num [partialSum,level,width]
    | succ k ih =>
      rw [partialSum,level_step,width_step]
      have hb := step_bound H hδ k
      simp only [div_eq_mul_inv] at ih hb ⊢
      linarith only [ih,hb,norm_add_le (partialSum H δ k) (step H δ k),
        mul_nonneg (sq_nonneg δ) (width_pos k).le]
  linarith only [hs n,mul_nonneg (sq_nonneg δ) (width_pos n).le,
    div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (level_pos n).le) hδ.le]

theorem tail_norm (hf : Reveals μ F B) {δ : ℝ} (hδ : 0 < δ) (n : ℕ) (r : ℝ)
    (hr : r ≤ 1) : ‖(F.past μ).residual r (partialSum H δ n)‖ ≤ 80*δ^2*(1-r) := by
  let G := F.past μ
  have hs (k) : ‖G.residual r (partialSum H δ k)‖ + 5*δ^2*leftOver k r ≤ 80*δ^2*(1-r) := by
    induction k with
    | zero =>
      simp only [partialSum,Past.residual,Past.predict,map_zero,sub_self,norm_zero,zero_add]
      have he : leftOver 0 r ≤ 16*(1-r) := min_le_right _ _
      linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg δ)]
    | succ k ih =>
      rw [partialSum,residual_add]
      rcases le_or_gt (instant (k+1)) r with h|h
      · rw [known H hf δ k h,add_zero]
        linarith only [ih,mul_le_mul_of_nonneg_left (leftOver_step k r) (sq_nonneg δ)]
      · have ht : ‖G.residual r (step H δ k)‖ ≤ δ^2*(4*width k) := residual_step H F hδ k r
        linarith only [ih,ht,norm_add_le (G.residual r (partialSum H δ k))
          (G.residual r (step H δ k)),mul_le_mul_of_nonneg_left (leftOver_drop k h) (sq_nonneg δ)]
  change ‖G.residual r _‖ ≤ _
  linarith only [hs n,mul_nonneg (sq_nonneg δ) (leftOver_nonneg n hr)]
end RegularCapacity.Positive
end
