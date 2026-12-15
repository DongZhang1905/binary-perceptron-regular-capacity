import RegularCapacity.Projection.TimeChange

/-!
# The distribution of the revealed column time

The image of the speed-weighted time measure is Lebesgue measure
on the revealed interval, even when the initial variance is one.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Projection

open MeasureTheory Filter Topology


namespace TimeChange
open Set

variable {μ : Measure ℝ} {t : ℝ → ℝ} (C : TimeChange μ t)

def weighted : Measure ℝ := μ.withDensity (fun x => ENNReal.ofReal (C.T x))

theorem mass {s : Set ℝ} (hs : MeasurableSet s) :
    C.weighted s = ENNReal.ofReal (∫ x in s, C.T x ∂μ) := by
  rw [weighted,withDensity_apply _ hs]
  exact (ofReal_integral_eq_lintegral_ofReal C.integrable.integrableOn
    (Eventually.of_forall C.nonneg)).symm

instance : IsFiniteMeasure C.weighted :=
  ⟨by rw [C.mass MeasurableSet.univ]; exact ENNReal.ofReal_lt_top⟩

variable [NullSingletonClass μ]

theorem substitute :
    Measure.map t C.weighted = volume.restrict (Ioc C.start 1) := by
  apply Measure.ext_of_Iic
  intro r
  rw [Measure.map_apply C.monotone.measurable measurableSet_Iic,
    C.mass (C.monotone.measurable measurableSet_Iic),Measure.restrict_apply measurableSet_Iic,
    inter_comm,Ioc_inter_Iic,Real.volume_Ioc]
  rcases le_or_gt C.start r with hr|hr
  · obtain ⟨u,hu,hs⟩ := C.last hr
    rw [setIntegral_congr_set hs,← hu,C.cumulative u,add_sub_cancel_left]
  · have he : t ⁻¹' Iic r = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x
      change ¬ t x ≤ r
      rw [C.cumulative]
      exact not_le.mpr (hr.trans_le (le_add_of_nonneg_right (integral_nonneg C.nonneg)))
    rw [he,setIntegral_empty,ENNReal.ofReal_zero,eq_comm,ENNReal.ofReal_eq_zero]
    exact sub_nonpos.mpr ((min_le_right _ _).trans hr.le)

end TimeChange
end RegularCapacity.Projection
end
