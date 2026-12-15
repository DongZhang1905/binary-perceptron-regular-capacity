import RegularCapacity.Positive.Affinity
import RegularCapacity.Projection.Link

/-!
# An explicit lower bound on each remaining column budget

This example only serves to give a feasible positive load. The
much sharper numerical lower bound uses a different column path.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Positive

open MeasureTheory Set Filter Topology
open Columns
open Projection

theorem lower_integral (r : ℝ) :
    (∫ t in r..1, 3/5*t*(1-t)) = (1-r)^2*(1+2*r)/10 := by
  have h : (fun t : ℝ => 3/5*t*(1-t)) = (fun t => 3/5*(t-t^2)) := by
    ext
    ring
  rw [h,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub
      ((show Continuous (fun t : ℝ => t) from continuous_id).intervalIntegrable _ _)
      ((show Continuous (fun t : ℝ => t^2) from continuous_id.pow 2).intervalIntegrable _ _),
    integral_id,integral_pow]
  norm_num
  ring

theorem budget {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    (1-r)^2/10 ≤ capacityAt examplePath.h r := by
  have h : (1-r)^2/10 ≤ (1-r)^2*(1+2*r)/10 := by
    gcongr
    exact le_mul_of_one_le_right (sq_nonneg _) (by linarith [hr.1])
  apply h.trans
  rw [← lower_integral,intervalIntegral.integral_of_le hr.2,capacityAt]
  apply integral_mono_ae _ (examplePath.integrable_sq r 1)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact example_affinity ⟨hr.1.trans ht.1.le,ht.2⟩
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.2).mp
      ((show Continuous (fun t : ℝ => 3/5*t*(1-t)) by fun_prop).intervalIntegrable _ _)
end RegularCapacity.Positive
end
