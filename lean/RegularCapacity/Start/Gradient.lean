import RegularCapacity.Start.Regression

/-!
# Bounding Gaussian derivative energy by the variance increment
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Start

open MeasureTheory Filter Topology Set
open Columns Flow Connector Retiming
open Smoothing (normal)
open scoped Real
variable {M N K : Law} {P : Columns.Path} {F H : Signal}
variable {x y z r t a b : ℝ} {f g : ℝ → ℝ}

open Smoothing (energy)

theorem average_payoff (hg : Payoff g) (hb : 0 < b) (a : ℝ) :
    Payoff (average a b g) :=
  ⟨(average_cont hg hb a).measurable,fun _ => bounded_integral fun _ => hg.bound _⟩

theorem fixed_integrable (hg : Payoff g) (a b : ℝ) :
    Integrable (fun z => g (combination a b z)^2) (normal.prod normal) := by
  have hm : Measurable (fun z => g (combination a b z)) :=
    hg.meas.comp (by unfold combination; fun_prop)
  simp only [sq]
  exact (integ hm (fun _ => hg.bound _)).mul_bdd hm.aestronglyMeasurable
    (Eventually.of_forall fun _ => hg.bound _)

theorem bound (hg : Payoff g) (hb : 0 < b) (a x : ℝ) :
    b^2 * deriv (average a b g) x ^ 2 ≤
      a^2 * ((∫ j, g (combination a b (x,j))^2 ∂normal) - (average a b g x)^2) := by
  have hp : Payoff (fun j => g (a*x+b*j)) :=
    ⟨hg.meas.comp (by fun_prop),fun _ => hg.bound _⟩
  rw [← mul_pow,derivative_eq hg hb a x,mul_pow]
  exact mul_le_mul_of_nonneg_left (le_sub_iff_add_le'.mpr (regression hp)) (sq_nonneg _)

theorem scaled (hg : Payoff g) (hb : 0 < b) (a : ℝ) :
    Integrable (fun x => b^2 * deriv (average a b g) x ^ 2) normal := by
  have hi := (fixed_integrable hg a b).integral_prod_left
  have hj := square_int (average_payoff hg hb a)
  refine Integrable.mono_nonneg ((hi.sub hj).const_mul (a^2)) ?_ ?_ ?_
  · exact (measurable_const.mul ((derivative_cont hg hb a).measurable.pow_const 2)).aestronglyMeasurable
  · exact Eventually.of_forall fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  exact Eventually.of_forall (bound hg hb a)

theorem derivative_mem (hg : Payoff g) (hb : 0 < b) (a : ℝ) :
    MemLp (deriv (average a b g)) 2 normal := by
  apply (memLp_two_iff_integrable_sq (derivative_cont hg hb a).measurable.aestronglyMeasurable).2
  have hx : (b^2)⁻¹ * b^2 = 1 := inv_mul_cancel₀ (sq_pos_of_pos hb).ne'
  refine ((scaled hg hb a).const_mul ((b^2)⁻¹)).congr ?_
  refine Eventually.of_forall fun x => ?_
  exact (mul_assoc _ _ _).symm.trans (by rw [hx,one_mul])

theorem gradient (hg : Payoff g) (hb : 0 < b) (he : a^2 + b^2 = 1) :
    b^2 * energy (deriv (average a b g)) ≤
      a^2 * (energy g - energy (average a b g)) := by
  have hi := fixed_integrable hg a b
  have hj := square_int (average_payoff hg hb a)
  have h := integral_mono (scaled hg hb a)
    ((hi.integral_prod_left.sub hj).const_mul (a^2)) (bound hg hb a)
  rw [integral_const_mul,integral_const_mul,integral_sub' hi.integral_prod_left hj,
    ← integral_prod _ hi,Polarization.pull (combination_law he) (square_int hg).aestronglyMeasurable] at h
  exact h

theorem second_moment (h : MeasurePreserving f normal M.μ) :
    energy f = M.moment :=
  Polarization.pull h M.sq_integrable.aestronglyMeasurable

end RegularCapacity.Start
end
