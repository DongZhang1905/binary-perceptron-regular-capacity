import RegularCapacity.Columns.Laws

/-!
# Symmetrizing the state and rate laws

Take the half sum with the image under reflection. The same positive
test and its reflection control the two component products.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Columns

open MeasureTheory Filter Topology Set
open Endpoint
namespace Law

variable (M : Law)

def flip : Law where
  μ := M.μ.map (fun x => -x)
  probability := ⟨by rw [Measure.map_apply (show Measurable (fun x : ℝ => -x) from measurable_id.neg) MeasurableSet.univ,
    preimage_univ,measure_univ]⟩
  support := by
    apply (ae_map_iff measurable_id.neg.aemeasurable measurableSet_Icc).mpr
    filter_upwards [M.support] with x hx
    exact ⟨neg_le_neg hx.2,neg_le.mpr hx.1⟩

theorem flip_eval {f : ℝ → ℝ} (hf : Continuous f) :
    M.flip.eval f = M.eval (fun x => f (-x)) :=
  integral_map measurable_id.neg.aemeasurable hf.measurable.aestronglyMeasurable

def symm : Law where
  μ := (2:ENNReal)⁻¹ • (M.μ + M.flip.μ)
  probability := by
    constructor
    rw [smul_apply,add_apply,measure_univ,measure_univ,one_add_one_eq_two,
      smul_eq_mul,ENNReal.inv_mul_cancel (by norm_num) (by simp)]
  support := by
    have he := ae_add_measure_iff.mpr (And.intro M.support M.flip.support)
    rw [ae_iff] at he ⊢
    rw [smul_apply,he,smul_zero]

theorem average {f : ℝ → ℝ} (hf : Continuous f) :
    M.symm.eval f = (M.eval f + M.eval (fun x => f (-x)))/2 := by
  rw [← M.flip_eval hf]
  unfold eval symm
  dsimp only
  rw [integral_smul_measure,integral_add_measure (M.integrable hf) (M.flip.integrable hf),
    ENNReal.toReal_inv,ENNReal.toReal_ofNat,smul_eq_mul]
  ring

theorem balanced {f : ℝ → ℝ} (hf : Continuous f) :
    M.symm.eval (fun x => f (-x)) = M.symm.eval f := by
  rw [M.average (f := fun x => f (-x)) (hf.comp continuous_id.neg), M.average hf]
  simp [add_comm]

theorem even {f : ℝ → ℝ} (hf : Continuous f) (he : ∀ x, f (-x) = f x) :
    M.symm.eval f = M.eval f := by
  rw [M.average hf,funext he]
  ring

end Law

def Path.symm (P : Path) : Path where
  state s := (P.state s).symm
  rate s := (P.rate s).symm
  continuous f hf := by
    simp only [Law.average _ hf]
    exact ((P.continuous f hf).add
      (P.continuous _ (hf.comp continuous_id.neg))).div_const _
  measurable f hf := by
    simp only [Law.average _ hf]
    exact ((P.measurable f hf).add
      (P.measurable _ (hf.comp continuous_id.neg))).div_const _
end RegularCapacity.Columns
end
