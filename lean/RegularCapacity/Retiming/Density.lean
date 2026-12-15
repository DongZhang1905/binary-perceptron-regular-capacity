import RegularCapacity.Bridge.Local
import RegularCapacity.Columns.Join

/-!
# Variable variance speeds on a compact interval
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Retiming

open MeasureTheory Filter Topology Set
open Columns Projection
variable {a b l r x y θ : ℝ} {v w : ℝ → ℝ} {P Q : Columns.Path}

structure Density (v : ℝ → ℝ) (a b : ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ v x
  measurable : Measurable v
  integrable : IntegrableOn v (Ioc a b)

def cum (a b : ℝ) (v : ℝ → ℝ) (x : ℝ) :=
  ∫ s in Iic x, v s ∂volume.restrict (Ioc a b)

theorem cum_eq (h : x ≤ b) : cum a b v x = ∫ s in Ioc a x, v s := by
  rw [cum,Measure.restrict_restrict measurableSet_Iic,inter_comm,Ioc_inter_Iic,inf_eq_right.mpr h]

theorem cum_start (v : ℝ → ℝ) (a b : ℝ) : cum a b v a = 0 := by
  rw [cum,Measure.restrict_restrict measurableSet_Iic,inter_comm,Ioc_inter_Iic,
    Ioc_eq_empty_of_le inf_le_right,setIntegral_empty]

theorem Density.mono (hv : Density v a b) : Monotone (cum a b v) := by
  intro x y h
  have hi : Integrable v (volume.restrict (Ioc a b)) := hv.integrable
  exact setIntegral_mono_set hi.integrableOn (Eventually.of_forall hv.nonneg)
    (Eventually.of_forall (Iic_subset_Iic.2 h))

theorem Density.cont (hv : Density v a b) : Continuous (cum a b v) := by
  apply continuous_iff_continuousAt.2
  intro x
  have hi : Integrable v (volume.restrict (Ioc a b)) := hv.integrable
  have hx : x < x+1 := by linarith
  exact (hi.integrableOn (s := Iic (x+1))).continuousOn_Iic_primitive_Iic.continuousAt
    (Iic_mem_nhds hx)

theorem Density.part (hv : Density v a b) (hl : a ≤ l) (hr : r ≤ b) :
    IntegrableOn v (Ioc l r) := hv.integrable.mono_set (Ioc_subset_Ioc hl hr)

theorem Density.diff (hv : Density v a b) (hl : a ≤ l) (hlr : l ≤ r) (hr : r ≤ b) :
    cum a b v r - cum a b v l = ∫ s in Ioc l r, v s := by
  rw [cum_eq hr,cum_eq (hlr.trans hr),← Ioc_union_Ioc_eq_Ioc hl hlr,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hv.part le_rfl (hlr.trans hr)) (hv.part hl hr),add_sub_cancel_left]

theorem Density.zero (hv : Density v a b) (hx : x ≤ a) : cum a b v x = 0 := by
  have hl := hv.mono hx
  rw [cum_start] at hl
  exact le_antisymm hl (integral_nonneg hv.nonneg)

theorem Density.end_value (_hv : Density v a b) (hx : b ≤ x) :
    cum a b v x = ∫ s in Ioc a b, v s := by
  rw [cum,Measure.restrict_restrict measurableSet_Iic,inter_comm,Ioc_inter_Iic,inf_eq_left.mpr hx]

end RegularCapacity.Retiming
end
