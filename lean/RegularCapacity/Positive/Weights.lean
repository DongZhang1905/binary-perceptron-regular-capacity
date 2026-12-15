import RegularCapacity.Positive.Mixtures
import RegularCapacity.Positive.Densities

/-!
# Normalization and bounds for the initial and final rate laws
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Positive

open MeasureTheory Set Filter Topology
open Columns

theorem tent_mass : (∫ x in (-1:ℝ)..1, tent x) = 1 := by
  have h := tent_id Test.square
  simp only [Test.square,intervalIntegral.integral_mul_const] at h
  linarith

theorem parabola_mass : (∫ x in (-1:ℝ)..1, parabola x) = 1 := by
  have h := parabola_id Test.square
  simp only [Test.square,intervalIntegral.integral_mul_const,integral_pow] at h
  norm_num at h
  linarith

theorem early_range {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) : early x ∈ Icc 0 (5/4) := by
  have h : |x| ≤ 1 := abs_le.mpr hx
  have he : early x = (1-|x|)*(5-3*|x|)/4 := by
    unfold early tent parabola
    nlinarith [sq_abs x]
  rw [he]
  exact ⟨div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num),
    by nlinarith [mul_nonneg (abs_nonneg x) (sub_nonneg.mpr h),abs_nonneg x]⟩

theorem parabola_range {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) : parabola x ∈ Icc 0 (5/4) := by
  unfold parabola
  constructor <;> nlinarith [hx.1,hx.2,sq_nonneg x]

theorem early_weight : Weight early := by
  refine ⟨cont_early,fun _ hx => (early_range hx).1,?_⟩
  unfold early
  rw [intervalIntegral.integral_sub ((cont_tent.intervalIntegrable _ _).const_mul _)
    (cont_parabola.intervalIntegrable _ _),intervalIntegral.integral_const_mul,
    tent_mass,parabola_mass]
  norm_num

theorem final_weight : Weight parabola :=
  ⟨cont_parabola,fun _ hx => (parabola_range hx).1,parabola_mass⟩

theorem uniform_weight : Weight (fun _ => 1/2) := by
  refine ⟨continuous_const,fun _ _ => by norm_num,?_⟩
  rw [intervalIntegral.integral_const,smul_eq_mul]
  norm_num

def uniform : Law := uniform_weight.law
def origin : Law := point 0 (by norm_num)
def signs : Law :=
  mix (point 1 (by norm_num)) (point (-1) (by norm_num)) (1/2) (by norm_num)
def middle : Law := mix uniform signs (1/4) (by norm_num)

theorem origin_eval (f : ℝ → ℝ) : origin.eval f = f 0 := point_eval _ _ f

theorem signs_eval {f : ℝ → ℝ} (hf : Continuous f) :
    signs.eval f = (f 1+f (-1))/2 := by
  rw [signs,mix_eval _ _ _ hf,point_eval,point_eval]
  ring

theorem uniform_eval (f : ℝ → ℝ) :
    uniform.eval f = 1/2 * ∫ x in (-1:ℝ)..1, f x := by
  rw [uniform,Weight.eval,intervalIntegral.integral_const_mul]

theorem middle_eval {f : ℝ → ℝ} (hf : Continuous f) :
    middle.eval f = 3/4*uniform.eval f+1/4*signs.eval f := by
  rw [middle,mix_eval _ _ _ hf]
  ring
end RegularCapacity.Positive
end
