import RegularCapacity.Entropy.Identity
import Mathlib.Analysis.Convex.Integral

/-!
# A uniform bound expressed only in the column clock
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Entropy

open MeasureTheory Filter Topology Set
open Columns Projection
variable {a r t x : ℝ} {P : Columns.Path}

def bound (r : ℝ) := 2*Real.binEntropy ((1-r)/2)

theorem bound_continuous : Continuous bound :=
  continuous_const.mul (Real.binEntropy_continuous.comp
    ((continuous_const.sub continuous_id).div_const _))

theorem bound_end : bound 1 = 0 := by simp [bound]

theorem shape_le (hx : x ∈ Icc (-1:ℝ) 1) :
    shape 1 x ≤ 2*Real.binEntropy ((1-x^2)/2) := by
  have hh : |x| ≤ 1 := abs_le.2 hx
  have ht : x^2 ≤ |x| := by nlinarith [sq_abs x,abs_nonneg x]
  have he : shape 1 x = 2*Real.binEntropy ((1-|x|)/2) := by
    rcases le_total x 0 with h|h
    · simp [shape,state,abs_of_nonpos h]
    · rw [← shape_even,shape,state,abs_of_nonneg h]
      ring_nf
  rw [he]
  exact mul_le_mul_of_nonneg_left
    (Real.binEntropy_strictMonoOn.monotoneOn
      ⟨by linarith,by linarith [abs_nonneg x]⟩
      ⟨by linarith,by nlinarith [sq_nonneg x]⟩ (by linarith)) (by norm_num)

theorem jensen (M : Law) : M.eval (shape 1) ≤ bound M.moment := by
  let g (x : ℝ) := (1-x^2)/2
  have hg : Continuous g := by unfold g; fun_prop
  have hm : ∀ᵐ x ∂M.μ, g x ∈ Icc 0 1 := M.sq_bound.mono fun x hx => by
    unfold g
    exact ⟨by linarith,by nlinarith [sq_nonneg x]⟩
  have hi := M.integrable (Real.binEntropy_continuous.comp hg)
  have ht := Real.strictConcave_binEntropy.concaveOn.le_map_integral
    Real.binEntropy_continuous.continuousOn isClosed_Icc hm (M.integrable hg) hi
  have he : (∫ x, g x ∂M.μ) = (1-M.moment)/2 := by
    rw [show g = fun x => (1-x^2)/2 from rfl,integral_div,
      integral_sub (integrable_const _) M.sq_integrable]
    exact congrArg (fun t => (t-M.moment)/2) (M.const 1)
  rw [he] at ht
  apply le_trans _ (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2))
  rw [← integral_const_mul]
  exact integral_mono_ae (M.integrable (cont_shape _)) (hi.const_mul _)
    (M.support.mono fun _ hx => shape_le hx)

theorem mean_bound (hp : Full P) (hr : r ∈ Icc (0:ℝ) 1) :
    (P.state r).eval (shape 1) ≤ bound r := by
  simpa only [hp.moment hr] using jensen (P.state r)

end RegularCapacity.Entropy
end
