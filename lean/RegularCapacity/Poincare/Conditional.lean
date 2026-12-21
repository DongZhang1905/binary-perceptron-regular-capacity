import RegularCapacity.Poincare.Replica
import RegularCapacity.Smoothing.Variance
import RegularCapacity.Split.Tests

/-!
# Two sharp prediction error bounds for the column and row coordinates
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Poincare

open MeasureTheory Filter Topology Set
open ProbabilityTheory
open Smoothing (normal energy)
open scoped Real
variable {f d : ℝ → ℝ} {a b r s : ℝ}
open Start

theorem continuous (hf : ∀ x y, AbsolutelyContinuousOnInterval f x y) : Continuous f := by
  refine continuous_iff_continuousAt.mpr fun x => (hf (x-1) (x+1)).continuousOn.continuousAt ?_
  rw [uIcc_of_le (by linarith : x-1 ≤ x+1)]
  exact Icc_mem_nhds (by linarith) (by linarith)

theorem conditional (he : a^2+b^2 = 1)
    (hf : ∀ x y, AbsolutelyContinuousOnInterval f x y)
    (hv : MemLp f 2 normal) (hd : MemLp (deriv f) 2 normal) :
    (∫ z, error a b f z ∂normal.prod normal) ≤ b^2 * energy (deriv f) := by
  have hm := (continuous hf).measurable
  have hi : Integrable (fun x => ∫ y, deriv f (a*x+b*y) ^ 2 ∂normal) normal :=
    (hd.comp_measurePreserving (combination_law he)).integrable_sq.integral_prod_left
  rw [integral_prod _ (error_mem he hm hv),← total he hd,← integral_const_mul]
  refine integral_mono_ae (error_mem he hm hv).integral_prod_left (hi.const_mul _) ?_
  filter_upwards [fibres he hm hv,fibres he (measurable_deriv f) hd] with x hx hx'
  exact le_trans (variance_eq_integral hx.aemeasurable).symm.le (slice hf hx hx')

theorem column (hs : s ∈ Icc (0:ℝ) 1) (hf : ∀ x y, AbsolutelyContinuousOnInterval f x y)
    (hv : MemLp f 2 normal) (hd : MemLp (deriv f) 2 normal) :
    energy f - energy (average √s √(1-s) f) ≤ (1-s) * energy (deriv f) := by
  have he : √s ^ 2 + √(1-s) ^ 2 = 1 := by
    rw [Real.sq_sqrt hs.1,Real.sq_sqrt (sub_nonneg.2 hs.2)]
    ring
  rw [← loss he (continuous hf).measurable hv]
  simpa only [Real.sq_sqrt (sub_nonneg.2 hs.2)] using conditional he hf hv hd

theorem row {U : ℝ → ℝ} (hr : r ∈ Icc (0:ℝ) 1) (hm : Monotone U)
    (hl : LipschitzWith 1 U) (Q : ℝ) :
    Smoothing.variance (Smoothing.displacement Q U) r ≤
      r^2 * energy (deriv (Smoothing.displacement Q U)) := by
  have he : √(1-r^2) ^ 2 + r^2 = 1 := by
    rw [Real.sq_sqrt (by nlinarith [hr.1,hr.2] : 0 ≤ 1-r^2)]
    ring
  have h := Smoothing.displacement_lipschitz hm hl Q
  obtain ⟨hv,hd⟩ := Split.lip_mem h
  exact conditional he (fun _ _ => h.lipschitzOnWith.absolutelyContinuousOnInterval) hv hd

end RegularCapacity.Poincare
end
