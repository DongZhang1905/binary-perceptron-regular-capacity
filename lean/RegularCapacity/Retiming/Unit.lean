import RegularCapacity.Retiming.Stationary
import RegularCapacity.Projection.Revealed

/-!
# Substitution to an arbitrary cumulative variance parameter with flat intervals
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Retiming

open MeasureTheory Filter Topology Set
open Columns Projection
variable {a b l r x y θ : ℝ} {v w : ℝ → ℝ} {P Q : Columns.Path}
variable {T : ℝ ≃o ℝ}

structure UnitSpeed (v : ℝ → ℝ) (a b : ℝ) : Prop extends Density v a b where
  order : a ≤ b
  mass : (∫ s in Ioc a b, v s) = 1

namespace UnitSpeed
variable (hv : UnitSpeed v a b)

def transform (hv : UnitSpeed v a b) :
    TimeChange (volume.restrict (Ioc a b)) (cum a b v) where
  U := a
  V := b
  start := 0
  T := v
  order := hv.order
  supported := (ae_restrict_mem measurableSet_Ioc).mono fun _ h => Ioc_subset_Icc_self h
  initial := le_rfl
  nonneg := hv.nonneg
  measurable := hv.measurable
  integrable := hv.integrable
  cumulative _ := (zero_add _).symm
  terminal := (cum_eq le_rfl).trans hv.mass

include hv

theorem finish : cum a b v b = 1 := (cum_eq le_rfl).trans hv.mass

theorem range (hx : x ∈ Icc a b) : cum a b v x ∈ Icc (0:ℝ) 1 :=
  ⟨integral_nonneg hv.nonneg,(hv.toDensity.mono hx.2).trans_eq hv.finish⟩

theorem push : Measure.map (cum a b v) (weighted v a b) = volume.restrict (Ioc 0 1) :=
  hv.transform.substitute

theorem plateau (hx : x ∈ Icc a b) :
    Iic x =ᵐ[weighted v a b] cum a b v ⁻¹' Iic (cum a b v x) := by
  have he : weighted v a b (cum a b v ⁻¹' Iic (cum a b v x)) = ENNReal.ofReal (cum a b v x) := by
    rw [← Measure.map_apply hv.toDensity.mono.measurable measurableSet_Iic,hv.push,
      Measure.restrict_apply measurableSet_Iic,inter_comm,Ioc_inter_Iic,Real.volume_Ioc,
      min_eq_right (hv.range hx).2,sub_zero]
  have hr : weighted v a b (Iic x) = ENNReal.ofReal (cum a b v x) :=
    hv.transform.mass measurableSet_Iic
  apply ae_eq_of_subset_of_measure_ge _ (he.trans hr.symm).le measurableSet_Iic.nullMeasurableSet
    (he.trans_ne ENNReal.ofReal_ne_top)
  exact fun _ h => hv.toDensity.mono h

theorem integrate_to (hx : x ∈ Icc a b) {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ y in Ioc 0 (cum a b v x), f y) = ∫ z in Ioc a x, v z * f (cum a b v z) := by
  have he := setIntegral_map (μ := weighted v a b) (measurableSet_Iic (a := cum a b v x))
    hf.aestronglyMeasurable hv.toDensity.mono.measurable.aemeasurable
  rw [hv.push,Measure.restrict_restrict measurableSet_Iic,inter_comm,Ioc_inter_Iic,
    inf_eq_right.2 (hv.range hx).2,← setIntegral_congr_set (hv.plateau hx),weighted,
    setIntegral_withDensity_eq_setIntegral_toReal_smul hv.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _ measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic,inter_comm,Ioc_inter_Iic,inf_eq_right.2 hx.2] at he
  simpa only [ENNReal.toReal_ofReal (hv.nonneg _),smul_eq_mul] using he
end UnitSpeed

end RegularCapacity.Retiming
end
