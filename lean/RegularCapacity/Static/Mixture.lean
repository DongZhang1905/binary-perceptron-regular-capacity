import RegularCapacity.Static.Compact
import RegularCapacity.Static.Simultaneous

/-!
# Convex combinations with the input law held fixed
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Static

open MeasureTheory Filter Topology Set
open Columns
open Smoothing (normal)
variable {M N : Columns.Law} {a b t : ℝ}

theorem mix (q r : Plan M) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b = 1) :
    ∃ s : Plan M, ∀ f : Triple → ℝ, Integrable f (μ q) → Integrable f (μ r) →
      (∫ x, f x ∂μ s) = a*(∫ x, f x ∂μ q)+b*(∫ x, f x ∂μ r) := by
  let ν := ENNReal.ofReal a • μ q+ENNReal.ofReal b • μ r
  have hp : IsProbabilityMeasure ν := by
    constructor
    simp only [ν,add_apply,smul_apply,measure_univ,smul_eq_mul,mul_one,
      ← ENNReal.ofReal_add ha hb,h,ENNReal.ofReal_one]
  have hf : ν.map Prod.fst = input M := by
    rw [show ν = ENNReal.ofReal a • μ q+ENNReal.ofReal b • μ r from rfl,
      Measure.map_add _ _ measurable_fst,Measure.map_smul _ measurable_fst.aemeasurable,
      Measure.map_smul _ measurable_fst.aemeasurable,(first q).map_eq,(first r).map_eq,
      ← add_smul,← ENNReal.ofReal_add ha hb,h,ENNReal.ofReal_one,one_smul]
  have hs : ∀ᵐ p ∂ν, p.2 ∈ Box := by
    rw [ae_iff]
    simp only [ν,add_apply,smul_apply,ae_iff.mp (support q),ae_iff.mp (support r),
      smul_zero,add_zero]
  refine ⟨⟨⟨ν,hp⟩,hf,hs⟩,fun f hq hr => ?_⟩
  change (∫ x, f x ∂ν) = _
  unfold ν
  rw [integral_add_measure (hq.smul_measure ENNReal.ofReal_ne_top)
    (hr.smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,integral_smul_measure,
    ENNReal.toReal_ofReal ha,ENNReal.toReal_ofReal hb]
  rfl

theorem pull {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ρ : Measure α} {ν : Measure β} {T : α → β} (h : MeasurePreserving T ρ ν)
    {f : β → ℝ} (hf : Measurable f) : (∫ x, f (T x) ∂ρ) = ∫ x, f x ∂ν := by
  rw [← integral_map h.measurable.aemeasurable hf.aestronglyMeasurable,h.map_eq]

end RegularCapacity.Static
end
