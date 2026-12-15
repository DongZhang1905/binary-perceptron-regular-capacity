import RegularCapacity.Endpoint.TestSpace

/-!
# Continuity of the local tests in their three arguments
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Endpoint

open Spectral

open MeasureTheory Filter Topology

instance (j : ℕ) : SecondCountableTopology (TestsAt j) :=
  TopologicalSpace.secondCountableTopology_induced _ Triple Subtype.val

namespace Rates
variable (R : Rates) (j : ℕ)

theorem drift_continuous :
    Continuous (fun q : TestsAt j => driftValue R.ν R.P R.g (testL q)) := by
  let C := testCap j
  have hg := (R.drift.integrable (by norm_num)).abs
  have hb : Integrable (fun x => 2*C*|R.g x|+R.P*C^2) R.ν :=
    (hg.const_mul _).add (integrable_const _)
  apply integral_continuous hb
  · intro q
    have hl := (testL_info q).1.measurable.aestronglyMeasurable (μ := R.ν)
    exact ((aestronglyMeasurable_const.mul hl).mul R.drift.aestronglyMeasurable).sub
      (aestronglyMeasurable_const.mul (hl.pow 2))
  · intro x
    exact ((continuous_const.mul (testL_cont j x)).mul continuous_const).sub
      (continuous_const.mul ((testL_cont j x).pow 2))
  · intro q x
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
      abs_of_nonneg R.speed,abs_of_nonneg (sq_nonneg (testL q x))]
    have h := (testL_info q).2.2 x
    have hx := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at hx
    exact add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h (by norm_num)) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hx R.speed)

theorem row_continuous :
    Continuous (fun q : TestsAt j => rowValue R.row R.r R.s (testD q)) := by
  apply integral_continuous (integrable_const (1+testCap j))
  · intro q
    exact (row_integrable R.row R.reference R.variance (testD_info q).1.1.measurable
      (testD_info q).2).1
  · intro x
    have hd := testD_cont j x
    have hw : Continuous (fun q : TestsAt j => weight (testD q x)) :=
      hd.div (continuous_const.add hd) (fun q =>
        (add_pos_of_pos_of_nonneg zero_lt_one ((testD_info q).2 x).1).ne')
    exact (hw.mul continuous_const).sub (hd.mul continuous_const)
  · intro q x
    have hd := (testD_info q).2 x
    have hw := weight_bounds hd.1
    have hr := R.reference.bounds x
    have hs := R.variance.bounds x
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg (mul_nonneg hw.1 hr.1),abs_of_nonneg (mul_nonneg hd.1 hs.1)]
    exact add_le_add ((mul_le_of_le_one_right hw.1 hr.2).trans hw.2.le)
      ((mul_le_of_le_one_right hd.1 hs.2).trans hd.2)


theorem column_continuous :
    Continuous (fun q : TestsAt j => columnValue R.col R.m R.k (testZ q)) := by
  have hc := inv_pos.mpr (testCap_pos j)
  apply Continuous.mul
  · apply integral_continuous (integrable_const (testCap j))
    · exact fun q => (R.law.weighted R.col hc.le (testZ_info q).1.1.measurable
        (testZ_info q).2).1
    · exact fun x => (testZ_cont j x).mul continuous_const
    · intro q x
      have hz := (testZ_info q).2 x
      have h₀ := hc.le.trans hz.1
      rw [abs_of_nonneg (mul_nonneg h₀ (R.law.bounds x).1)]
      exact (mul_le_of_le_one_right h₀ (R.law.bounds x).2).trans hz.2
  · apply integral_continuous (integrable_const (1/(testCap j)⁻¹))
    · exact fun q => (R.rate.divided R.col hc (testZ_info q).1.1.measurable
        (testZ_info q).2).1
    · exact fun x => continuous_const.div (testZ_cont j x)
        (fun q => (hc.trans_le ((testZ_info q).2 x).1).ne')
    · intro q x
      have hz := (testZ_info q).2 x
      rw [abs_of_nonneg (div_nonneg (R.rate.bounds x).1 (hc.le.trans hz.1))]
      exact div_le_div₀ zero_le_one (R.rate.bounds x).2 hc hz.1

def evalTest (q : TestsAt j) := R.deviation (testL q) (testD q) (testZ q)

theorem continuous_evalTest : Continuous (R.evalTest j) :=
  (continuous_const.mul ((R.drift_continuous j).add
    ((R.row_continuous j).div_const R.p))).sub
    (continuous_const.mul (R.column_continuous j))

end Rates

end RegularCapacity.Endpoint
end
