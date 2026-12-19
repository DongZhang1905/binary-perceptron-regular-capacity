import RegularCapacity.Continuation.Initial
import RegularCapacity.Continuation.Budget

/-!
# Attainment of the continuation test on the filtration of the starting margin and the new Brownian motion
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Continuation

open MeasureTheory Filter Topology Set
open ProbabilityTheory Stochastic MathFin.ItoIntegralL2 Predictable
open scoped InnerProductSpace Real
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {B : NNReal → Ω → ℝ} {H : IsPreBrownianReal B μ}
variable {s t a b : NNReal} {D : Lp ℝ 2 μ} {P : Columns.Path}
open Smoothing Columns
variable {q : NNReal} {f U : ℝ → ℝ}

/-- The column pair and the row control in the continuation test.
The L² class identifies the Itô integral, while its progressive representative
specifies the volatility and the cost at ordinary times. -/
structure Witness (μ : Measure Ω) [IsProbabilityMeasure μ] (a Q : ℝ) (f U : ℝ → ℝ) where
  columns : Columns.Path
  equation : Control columns
  remaining : (columns.state 0).remaining = 1-Q
  initialColumn : MeasurePreserving f normal (columns.state 0).μ
  Y : Ω → ℝ
  initialRow : MeasurePreserving Y μ (initialLaw Q U)
  nonnegative : ∀ ω, 0 ≤ Y ω
  square : MemLp Y 2 μ
  W : NNReal → Ω → ℝ
  continuous : ∀ ω, Continuous fun t => W t ω
  independent : IndepFun Y (fun ω t => W t ω) μ
  F : Filtration NNReal m
  brownian : IsFilteredPreBrownian W F μ
  joint : ∀ u, F u = MeasurableSpace.comap Y inferInstance ⊔ natFiltration brownian.measurable_eval u
  sigma : NNReal → Ω → ℝ
  progressive : IsStronglyProgressive F sigma
  range : ∀ t ω, sigma t ω ∈ Icc (0:ℝ) 1
  integrand : Space μ F 1
  representative : ⇑integrand =ᵐ[domain μ F 1] Function.uncurry sigma
  terminal : ∀ᵐ ω ∂μ, 0 ≤ Y ω + Innovation.J brownian integrand ω
  budget : ∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) 1),
    √a * √(∫ ω, (1-sigma x.toNNReal ω)^2 ∂μ) ≤ columns.h x

def witness (hi : Split.Initialization H P D q f U) :
    Witness μ Canonical.value q f U where
  columns := tail P q
  equation := control hi.optimum.full ⟨q.coe_nonneg,hi.tests.range.2⟩
  remaining := remaining hi.optimum.full ⟨q.coe_nonneg,hi.tests.range.2⟩
  initialColumn := column_law hi
  Y := (initAnchor hi).Y
  initialRow := margin_law hi
  nonnegative := margin_nonneg hi
  square := (initAnchor hi).matches_mem (initial_match hi)
  W := (initAnchor hi).W
  continuous := (initAnchor hi).cont
  independent := (initAnchor hi).independent
  F := (initAnchor hi).joint
  brownian := (initAnchor hi).brownian
  joint _ := rfl
  sigma := (initAnchor hi).volatility D
  progressive := (initAnchor hi).progressive D
  range := (initAnchor hi).range D
  integrand := (initAnchor hi).sigma D
  representative := (initAnchor hi).volatility_eq hi.optimum
  terminal := (initAnchor hi).terminal (initial_match hi) hi.optimum.terminal
  budget := (initAnchor hi).budget hi.optimum hi.time

/-- At the actual variational optimum the two initialization tests and
the full continuation test hold together, with equality in the first test. -/
theorem attained (H : IsPreBrownianReal B μ) :
    ∃ Q f U, Split.Tests Canonical.value Q f U ∧ Nonempty (Witness μ Canonical.value Q f U) := by
  obtain ⟨_,_,q,f,U,hi⟩ := Split.attained H
  exact ⟨q,f,U,hi.tests,⟨witness hi⟩⟩

theorem canonical :
    ∃ Q f U, Split.Tests Canonical.value Q f U ∧
      Nonempty (Witness Canonical.law Canonical.value Q f U) :=
  attained Canonical.observations

end RegularCapacity.Continuation
end
