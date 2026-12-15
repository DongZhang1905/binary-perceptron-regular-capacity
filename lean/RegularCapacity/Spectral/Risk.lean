import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith

/-!
# Finite probability bookkeeping

We bound the outer measure of failures. In particular, set inclusions
and union bounds do not impose a measurability hypothesis on a supremum
over uncountably many parameters.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Spectral

open MeasureTheory

variable {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
variable {P Q : Ω → Prop} {p q : ℝ}

def risk (μ : Measure Ω) (P : Ω → Prop) := μ.real {ω | ¬ P ω}

omit [IsFiniteMeasure μ] in
theorem risk_nonneg : 0 ≤ risk μ P := measureReal_nonneg

theorem risk_mono (h : ∀ ω, P ω → Q ω) : risk μ Q ≤ risk μ P :=
  measureReal_mono fun ω hq hp => hq (h ω hp)

theorem risk_transfer (hp : risk μ P ≤ p) (h : ∀ ω, P ω → Q ω) :
    risk μ Q ≤ p := (risk_mono h).trans hp

theorem risk_and (hp : risk μ P ≤ p) (hq : risk μ Q ≤ q) :
    risk μ (fun ω => P ω ∧ Q ω) ≤ p+q := by
  refine le_trans (measureReal_mono (s₂ := {ω | ¬ P ω} ∪ {ω | ¬ Q ω}) ?_)
    ((measureReal_union_le _ _).trans (add_le_add hp hq))
  intro ω h
  exact or_iff_not_imp_left.mpr fun h' hq' => h ⟨not_not.mp h',hq'⟩

omit [IsFiniteMeasure μ] in
theorem risk_all [Fintype α] {P : α → Ω → Prop}
    (h : ∀ i, risk μ (P i) ≤ p) :
    risk μ (fun ω => ∀ i, P i ω) ≤ Fintype.card α * p := by
  have hs : {ω | ¬ ∀ i, P i ω} = ⋃ i, {ω | ¬ P i ω} := by
    ext
    simp
  rw [risk,hs]
  apply (measureReal_iUnion_fintype_le _).trans
  simpa only [risk,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    (Finset.sum_le_sum (s := Finset.univ) fun i _ => h i)

omit [IsFiniteMeasure μ] in
theorem risk_finset (s : Finset α) {P : α → Ω → Prop}
    (h : ∀ i ∈ s, risk μ (P i) ≤ p) :
    risk μ (fun ω => ∀ i ∈ s, P i ω) ≤ s.card * p := by
  have hs : {ω | ¬ ∀ i ∈ s, P i ω} = ⋃ i ∈ s, {ω | ¬ P i ω} := by
    ext
    simp
  rw [risk,hs]
  apply (measureReal_biUnion_finset_le _ _).trans
  simpa only [risk,Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum h

end RegularCapacity.Spectral
end
