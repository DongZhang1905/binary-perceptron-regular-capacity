import RegularCapacity.Spectral.Comparison
import Mathlib.Probability.Independence.Basic

/-!
# Conditioning before testing a quadratic form

The random coefficient is independent of the tested vector. The norm
constraint is imposed on that coefficient alone, inside the product
integral. No event involving the undeleted matrix is conditioned on.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Spectral

open Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable [DecidableEq ι] [DecidableEq κ]

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {q : ℝ}

theorem independent_risk {Y : Ω → α} {X : Ω → β} {P : α → β → Prop}
    (hy : Measurable Y) (hx : Measurable X) (hi : IndepFun Y X μ)
    (hp : MeasurableSet {z : α × β | P z.1 z.2})
    (hq : 0 ≤ q) (h : ∀ a, risk μ (fun ω => P a (X ω)) ≤ q) :
    risk μ (fun ω => P (Y ω) (X ω)) ≤ q := by
  let F : Set (α × β) := {z | ¬ P z.1 z.2}
  have hf : MeasurableSet F := hp.compl
  have hmap := hi.map_prod_eq_prod_map_map hy.aemeasurable hx.aemeasurable
  have hs : ∀ a, (μ.map X) (Prod.mk a ⁻¹' F) ≤ ENNReal.ofReal q := by
    intro a
    rw [Measure.map_apply hx (hf.preimage measurable_prodMk_left)]
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) hq).mpr (h a)
  apply ENNReal.toReal_le_of_le_ofReal hq
  change μ ((fun ω => (Y ω,X ω)) ⁻¹' F) ≤ _
  rw [← Measure.map_apply (hy.prodMk hx) hf,hmap,Measure.prod_apply hf]
  calc
    _ ≤ ∫⁻ _a, ENNReal.ofReal q ∂(μ.map Y) := lintegral_mono hs
    _ = _ := by rw [lintegral_const,Measure.map_apply hy MeasurableSet.univ,
                    Set.preimage_univ,measure_univ,mul_one]

/-- Use the ordinary Borel structure on finite real matrices. -/
scoped instance matrixMeasurable : MeasurableSpace (Matrix ι κ ℝ) := borel _
scoped instance matrixBorel : BorelSpace (Matrix ι κ ℝ) := ⟨rfl⟩

omit [DecidableEq ι] [DecidableEq κ] in
theorem continuous_energy : Continuous (energy : (ι → ℝ) → ℝ) := by
  simp only [funext energy_dot]
  exact continuous_id.dotProduct continuous_id

omit [DecidableEq ι] [DecidableEq κ] in
theorem bound_closed (K : ℝ) : IsClosed {F : Matrix ι κ ℝ | Bound F K} := by
  have he : {F : Matrix ι κ ℝ | Bound F K} =
      ⋂ v, {F : Matrix ι κ ℝ | energy (F *ᵥ v) ≤ K*energy v} := by
    ext F
    simp [Bound]
  rw [he]
  exact isClosed_iInter fun _ => isClosed_le
    (continuous_energy.comp (continuous_id.matrix_mulVec continuous_const)) continuous_const


omit [DecidableEq ι] in
theorem QuadTail.condition {n K ε : ℝ} {X : Ω → ι → ℝ} {Y : Ω → Matrix ι ι ℝ}
    (ht : QuadTail μ X n K ε q) (hq : 0 ≤ q)
    (hy : Measurable Y) (hx : Measurable X) (hi : IndepFun Y X μ) :
    risk μ (fun ω => Bound (Y ω) K →
      |X ω ⬝ᵥ Y ω *ᵥ X ω - (Y ω).trace/n| ≤ ε) ≤ q := by
  let P := fun (F : Matrix ι ι ℝ) (x : ι → ℝ) =>
    Bound F K → |x ⬝ᵥ F *ᵥ x - F.trace/n| ≤ ε
  have hp : MeasurableSet {z : Matrix ι ι ℝ × (ι → ℝ) | P z.1 z.2} := by
    have h₁ : MeasurableSet {z : Matrix ι ι ℝ × (ι → ℝ) | Bound z.1 K} :=
      (bound_closed K).measurableSet.preimage measurable_fst
    have h₂ : MeasurableSet {z : Matrix ι ι ℝ × (ι → ℝ) |
        |z.2 ⬝ᵥ z.1 *ᵥ z.2 - z.1.trace/n| ≤ ε} :=
      (isClosed_le ((continuous_snd.dotProduct
        (continuous_fst.matrix_mulVec continuous_snd)).sub
        (continuous_fst.matrix_trace.div_const n)).abs continuous_const).measurableSet
    simpa only [P,Set.compl_ofPred,Set.ofPred_or,imp_iff_not_or] using h₁.compl.union h₂
  apply independent_risk hy hx hi hp hq
  intro F
  by_cases hb : Bound F K
  · exact risk_transfer (ht F hb) fun _ h _ => h
  · simpa [risk,P,hb] using hq

theorem measurable_inverse : Measurable (fun F : Matrix ι ι ℝ => F⁻¹) := by
  simp only [Matrix.inv_def,Ring.inverse_eq_inv]
  exact continuous_id.matrix_det.measurable.inv.smul continuous_id.matrix_adjugate.measurable

end RegularCapacity.Spectral
end
