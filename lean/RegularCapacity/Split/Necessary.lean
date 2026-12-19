import RegularCapacity.Split.Tests

/-!
# Attainment of both initialization tests on the very same optimizing trajectory
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Split

open MeasureTheory Filter Topology Set
open Columns Projection ProbabilityTheory Tightness RegularCapacity.Positive
open Bridge
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {B : NNReal → Ω → ℝ} {D : Lp ℝ 2 μ} {P : Columns.Path}
variable (H : IsPreBrownianReal B μ)
open Smoothing Retiming Slack
variable {q : NNReal} {U : ℝ → ℝ} {r t u : ℝ}
open Start
open scoped Real

/-- One pair supplies the complete initialization data at its unique interior switch. -/
structure Initialization (H : IsPreBrownianReal B μ) (P : Columns.Path) (D : Lp ℝ 2 μ)
    (q : NNReal) (f U : ℝ → ℝ) : Prop where
  optimum : Optimum (natural H) (endpoint H) P D
  row_data : Initial H D P q U
  column_data : Column P q (cost H q U) f
  time : Transition (capacityAt P.h - row H D) q
  rates : ∀ᵐ t ∂volume, (t ∈ Ioo 0 (q:ℝ) → Midpoint.rate H D t < P.h t^2) ∧
    (t ∈ Ioo (q:ℝ) 1 → Midpoint.rate H D t = P.h t^2)
  tests : Tests Canonical.value q f U

theorem necessary (hd : Optimum (natural H) (endpoint H) P D) :
    ∃ (q : NNReal) (f U : ℝ → ℝ), Initialization H P.symm D q f U := by
  obtain ⟨q,⟨U,hi⟩,_⟩ := Smoothing.initial H hd.symm
  obtain ⟨f,hf⟩ := column_limit H hd.symm hi
  have ht := transition H hd.symm hi
  have he := tests H hd.symm hi hf
  rw [Canonical.same_value H] at he
  exact ⟨q,f,U,hd.symm,hi,hf,ht,Midpoint.rates H hd.symm ht,he⟩

theorem attained : ∃ P D q f U, Initialization H P D q f U := by
  obtain ⟨P,D,h⟩ := exists_optimum H (revealed H) (endpoint_ae H)
  exact ⟨P.symm,D,necessary H h⟩

theorem scalar_tests :
    ∃ (Q : ℝ) (f U : ℝ → ℝ), Tests Canonical.value Q f U := by
  obtain ⟨P,D,q,f,U,h⟩ := attained Canonical.observations
  exact ⟨q,f,U,h.tests⟩

end RegularCapacity.Split
end
