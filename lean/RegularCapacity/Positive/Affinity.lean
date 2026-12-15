import RegularCapacity.Positive.Equation

/-!
# A pointwise lower bound for the explicit affinity

The rate density is at most 5/4. The state contains a uniform
component of mass (3/2)t(1-t). Compare the same positive test on
both laws and use unit affinity of the rate law with itself.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Positive

open MeasureTheory Set Filter Topology
open Columns
open Endpoint

theorem self_overlap (M : Law) : overlap M.μ M.μ = 1 := by
  have h : Represents M.μ M.μ (fun _ => 1) := by
    refine ⟨⟨measurable_const,fun x => ⟨zero_le_one,le_rfl⟩⟩,?_⟩
    simp only [ENNReal.ofReal_one]
    exact withDensity_one.symm
  rw [independent h h]
  simp [affinity]

variable {z : ℝ → ℝ} {t : ℝ} {w : ℝ → ℝ}

theorem weighted_compare (hw : Weight w) (hb : ∀ x ∈ Icc (-1:ℝ) 1, w x ≤ 5/4)
    (hc : Continuous z) (hz : ∀ x, 0 ≤ z x) :
    hw.law.eval z ≤ 5/2*uniform.eval z := by
  rw [Weight.eval,uniform_eval,← mul_assoc,show (5:ℝ)/2*(1/2) = 5/4 by norm_num,
    ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on (by norm_num)
    ((hw.continuous.mul hc).intervalIntegrable _ _) ((continuous_const.mul hc).intervalIntegrable _ _)
    (fun x hx => mul_le_mul_of_nonneg_right (hb x hx) (hz x))

theorem upper_rate (ht : t ∈ Icc (0:ℝ) 1)
    (hc : Continuous z) (hz : ∀ x, 0 ≤ z x) :
    (rate t ht).eval z ≤ 5/2*uniform.eval z := by
  rw [rate_eval ht hc]
  have h₁ := weighted_compare early_weight (fun _ hx => (early_range hx).2) hc hz
  have h₂ := weighted_compare final_weight (fun _ hx => (parabola_range hx).2) hc hz
  apply (add_le_add (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left h₂ ht.1)).trans
  exact le_of_eq (by ring)

theorem lower_state (ht : t ∈ Icc (0:ℝ) 1)
    (hc : Continuous z) (hz : ∀ x, 0 ≤ z x) :
    3/2*t*(1-t)*uniform.eval z ≤ (state t ht).eval z := by
  rw [state_eval _ hc,middle_eval hc]
  have h₁ : 0 ≤ origin.eval z := integral_nonneg hz
  have h₂ : 0 ≤ signs.eval z := integral_nonneg hz
  linarith only [mul_nonneg (sq_nonneg (1-t)) h₁,mul_nonneg (sq_nonneg t) h₂,
    mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) h₂]

theorem compare_laws (ht : t ∈ Icc (0:ℝ) 1)
    (hc : Continuous z) (hz : ∀ x, 0 ≤ z x) :
    3/5*t*(1-t)*(rate t ht).eval z ≤ (state t ht).eval z := by
  have ht' := mul_nonneg (mul_nonneg (by norm_num : 0 ≤ (3:ℝ)/5) ht.1)
    (sub_nonneg.mpr ht.2)
  apply (mul_le_mul_of_nonneg_left (upper_rate ht hc hz) ht').trans
  exact (le_of_eq (by ring)).trans (lower_state ht hc hz)

theorem example_affinity (ht : t ∈ Icc (0:ℝ) 1) :
    3/5*t*(1-t) ≤ examplePath.h t^2 := by
  rw [Path.h,(at_time ht).1,(at_time ht).2]
  apply (formula _ _).2
  rintro _ ⟨z,hz,rfl⟩
  have hu := trial_bound (rate t ht).μ (rate t ht).μ hz
  rw [self_overlap,one_pow] at hu
  obtain ⟨hc,c,hc',_,hb⟩ := hz
  have hn (x) := hc'.le.trans (hb x).1
  have hp := mul_nonneg (mul_nonneg (by norm_num : 0 ≤ (3:ℝ)/5) ht.1)
    (sub_nonneg.mpr ht.2)
  apply (le_mul_of_one_le_right hp hu).trans
  rw [trial,trial,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (compare_laws ht hc hn)
    (integral_nonneg fun x => inv_nonneg.mpr (hn x))
end RegularCapacity.Positive
end
