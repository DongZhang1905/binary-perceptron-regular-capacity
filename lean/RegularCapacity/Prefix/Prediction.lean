import RegularCapacity.Prefix.Data

/-!
# Derivative test controls every prefix prediction error
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Prefix

open MeasureTheory Filter Topology Set
open Smoothing Start Split
open scoped Real
variable {a b Q s t v : ℝ} {f U : ℝ → ℝ}

def clock (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  energy (average √s √(1-s) f)

theorem cost_nonneg (d : ℝ → ℝ) : 0 ≤ energy d :=
  integral_nonneg fun _ => sq_nonneg _

/-- At variance time t = F(s) use just the derivative test to bound
the conditional error from t up to the split. -/
theorem prediction (h : Data a Q f U) (hs : s ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1)
    (ht : clock f s = Q * (1-v^2)) :
    variance (displacement Q U) v ≤ (1-s) * energy (displacement Q U) := by
  have hc : Q - clock f s ≤ (1-s) * energy (deriv f) := by
    rw [← h.variance]
    exact Poincare.column hs h.absolute h.mem h.derivative
  have he : Q*v^2 ≤ (1-s) * energy (deriv f) := by
    rw [ht] at hc
    linarith only [hc]
  refine (Poincare.row hv h.monotone h.lipschitz Q).trans ?_
  apply le_of_mul_le_mul_left _ h.range.1
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right he (cost_nonneg _)).trans ?_
  rw [mul_assoc,mul_left_comm Q]
  exact mul_le_mul_of_nonneg_left h.slope (sub_nonneg.2 hs.2)

theorem remaining (h : Data a Q f U) (ha : 0 ≤ a)
    (hs : s ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1)
    (ht : clock f s = Q * (1-v^2)) :
    a * variance (displacement Q U) v ≤ (1-s) * covariance f ^ 2 := by
  refine (mul_le_mul_of_nonneg_left (prediction h hs hv ht) ha).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left h.total (sub_nonneg.2 hs.2)

end RegularCapacity.Prefix
end
