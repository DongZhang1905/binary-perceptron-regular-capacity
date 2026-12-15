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

def partialSum : ℕ → Lp ℝ 2 μ
  | 0 => 0
  | n+1 => partialSum n + step H n

theorem covers (n : ℕ) :
    ∀ᵐ ω ∂μ, 0 ≤ B (clock n) ω + partialSum H n ω := by
  induction n with
  | zero =>
    rw [clock_zero,partialSum]
    filter_upwards [H.eval_zero_ae_eq_zero] with ω h₁
    simp [h₁]
  | succ n ih =>
    rw [partialSum]
    filter_upwards [ih,step_ae H n,Lp.coeFn_add (partialSum H n) (step H n)] with ω hi he hs
    rw [hs,Pi.add_apply,he,pay,increment,Pi.sub_apply]
    linarith [le_max_right (level n) (-(B (clock (n+1)) ω-B (clock n) ω))]

theorem total_norm (n : ℕ) : ‖partialSum H n‖ ≤ 7 := by
  have hs (k) : ‖partialSum H k‖ + 2*level k + 5*width k ≤ 7 := by
    induction k with
    | zero => norm_num [partialSum,level,width]
    | succ k ih =>
      rw [partialSum,level_step,width_step]
      linarith [norm_add_le (partialSum H k) (step H k),step_bound H k,width_pos k]
  linarith [hs n,width_pos n,level_pos n]

theorem tail_norm (hf : Reveals μ F B) (n : ℕ) (r : ℝ) (hr : r ≤ 1) :
    ‖(F.past μ).residual r (partialSum H n)‖ ≤ 80*(1-r) := by
  let G := F.past μ
  have hs (k) : ‖G.residual r (partialSum H k)‖ + 5*leftOver k r ≤ 80*(1-r) := by
    induction k with
    | zero =>
      simp only [partialSum,Past.residual,Past.predict,map_zero,sub_self,norm_zero,zero_add]
      linarith [show leftOver 0 r ≤ 16*(1-r) from min_le_right _ _]
    | succ k ih =>
      rw [partialSum,residual_add]
      rcases le_or_gt (instant (k+1)) r with h|h
      · rw [known H hf k h,add_zero]
        linarith [leftOver_step k r]
      · have ht : ‖G.residual r (step H k)‖ ≤ 4*width k := residual_step H F k r
        linarith [norm_add_le (G.residual r (partialSum H k)) (G.residual r (step H k)),
          leftOver_drop k h]
  change ‖G.residual r _‖ ≤ _
  linarith [hs n,leftOver_nonneg n hr]
end RegularCapacity.Positive
end
