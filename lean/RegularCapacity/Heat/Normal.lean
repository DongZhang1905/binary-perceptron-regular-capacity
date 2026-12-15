import RegularCapacity.Heat.Derivatives
import RegularCapacity.Smoothing.Normal

/-!
# The same kernel integrals in standard normal coordinates
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Heat

open MeasureTheory Filter Topology Set
open ProbabilityTheory
open scoped Real
variable {t x y d L z u : ℝ} {f : ℝ → ℝ}
open Smoothing

theorem translate (ht : 0 ≤ t) (x : ℝ) :
    MeasurePreserving (fun g : ℝ => x+√t*g) normal (gaussianReal x t.toNNReal) := by
  have ha : MeasurePreserving (fun g : ℝ => x+g) (gaussianReal 0 t.toNNReal)
      (gaussianReal x t.toNNReal) :=
    ⟨measurable_const.add measurable_id,by rw [gaussianReal_map_const_add,zero_add]⟩
  have h := ha.comp (normal_scale t.toNNReal)
  rw [Real.coe_toNNReal _ ht] at h
  exact h

theorem normal_eq (hf : Measurable f) (ht : 0 < t) (x : ℝ) :
    conv k f t x = ∫ g, f (x+√t*g) ∂normal := by
  have h := translate ht.le x
  rw [← integral_map h.measurable.aemeasurable hf.aestronglyMeasurable,h.map_eq,
    integral_gaussianReal_eq_integral_smul (Real.toNNReal_pos.2 ht).ne',conv,pdf ht.le x]
  rfl

theorem normal_first (hf : Measurable f) (ht : 0 < t) (x : ℝ) :
    conv kx f t x = ∫ g, g/√t*f (x+√t*g) ∂normal := by
  have hp : 0 < √t := by positivity
  have hm : Measurable (fun y => (y-x)/t*f y) := by fun_prop
  have he := normal_eq hm ht x
  unfold conv kx at *
  refine Eq.trans ?_ (he.trans ?_)
  · apply integral_congr_ae
    exact Eventually.of_forall fun y => by ring
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  dsimp only
  rw [add_sub_cancel_left]
  congr 1
  field_simp
  rw [Real.sq_sqrt ht.le,mul_comm]

theorem normal_second (hf : Measurable f) (ht : 0 < t) (x : ℝ) :
    conv kxx f t x = ∫ g, (g^2-1)/t*f (x+√t*g) ∂normal := by
  have hm : Measurable (fun y => (((y-x)/t)^2-t⁻¹)*f y) := by fun_prop
  have he := normal_eq hm ht x
  unfold conv kxx at *
  refine Eq.trans ?_ (he.trans ?_)
  · apply integral_congr_ae
    exact Eventually.of_forall fun y => by ring
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  dsimp only
  rw [add_sub_cancel_left,div_pow,mul_pow,Real.sq_sqrt ht.le]
  field_simp

end RegularCapacity.Heat
end
