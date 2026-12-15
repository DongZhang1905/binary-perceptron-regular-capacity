import RegularCapacity.Positive.Path

/-!
# Checking the column equation for the explicit interpolation
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Positive

open MeasureTheory Set Filter Topology
open Columns

theorem affine_integral (a b t : ℝ) (ht : 0 ≤ t) :
    (∫ s in Ioc 0 t, (1-s)*a+s*b) = (t-t^2/2)*a+t^2/2*b := by
  rw [← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_mul_const,intervalIntegral.integral_mul_const,
    intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      ((show Continuous (fun s : ℝ => s) from continuous_id).intervalIntegrable _ _),
    integral_id,intervalIntegral.integral_const,smul_eq_mul]
  ring

theorem example_evolves : Evolves examplePath 1 0 1 := by
  intro T t ht
  have he : (∫ s in Ioc 0 t, (examplePath.rate s).eval T.dd) =
      ∫ s in Ioc 0 t, (1-s)*early_weight.law.eval T.dd+s*final_weight.law.eval T.dd := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have h : s ∈ Icc (0:ℝ) 1 := ⟨hs.1.le,hs.2.trans ht.2⟩
    exact congrArg (fun M : Law => M.eval T.dd) (at_time h).2 |>.trans
      (rate_eval h T.continuous)
  rw [example_start,(at_time ht).1,state_eval _ T.cont,he,affine_integral _ _ _ ht.1,
    early_flux,final_flux,origin_eval]
  ring

theorem example_full : Full examplePath := by
  have hz : (examplePath.state 0).moment = 0 := by
    simpa only [Law.moment,Test.square,zero_pow (by norm_num : 2 ≠ 0)]
      using example_start Test.square
  exact full_iff.mpr ⟨example_evolves,Law.zero_iff _ |>.mp hz⟩
end RegularCapacity.Positive
end
