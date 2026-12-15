import RegularCapacity.Connector.Step
import RegularCapacity.Static.Coupling

/-!
# An abstract initial state, independent Gaussian coordinate and martingale output
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Connector

open MeasureTheory Filter Topology Set
open Columns Flow
open Smoothing (normal)
open scoped Real
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X G Y : Ω → ℝ} {M N : Law} {F : Signal} {p : ℝ → ℝ}

abbrev info {α : Type*} [MeasurableSpace α] (Z : Ω → α) :=
  MeasurableSpace.comap Z inferInstance

def pair (X G : Ω → ℝ) (ω : Ω) := (X ω,G ω)

structure Joint (μ : Measure Ω) (X G Y : Ω → ℝ) (M N : Law) : Prop where
  input : MeasurePreserving (pair X G) μ (base M)
  output : MeasurePreserving Y μ N.μ
  condition : μ[Y | info X] =ᵐ[μ] X

def Cov (μ : Measure Ω) (G Y : Ω → ℝ) := ∫ ω, G ω * Y ω ∂μ

omit [IsProbabilityMeasure μ] in
theorem bounded_law (h : MeasurePreserving X μ M.μ) : Bounded μ X :=
  ⟨h.measurable,(h.quasiMeasurePreserving.ae M.support).mono fun _ hw => abs_le.mpr hw⟩

omit [IsProbabilityMeasure μ] in
theorem Joint.left (h : Joint μ X G Y M N) : MeasurePreserving X μ M.μ :=
  (Static.initial M).comp h.input

omit [IsProbabilityMeasure μ] in
theorem Joint.first (h : Joint μ X G Y M N) : Bounded μ X := bounded_law h.left

omit [IsProbabilityMeasure μ] in
theorem Joint.last (h : Joint μ X G Y M N) : Bounded μ Y := bounded_law h.output

omit [IsProbabilityMeasure μ] in
theorem Joint.noise (h : Joint μ X G Y M N) : MeasurePreserving G μ normal :=
  (measurePreserving_snd (μ := M.μ) (ν := normal)).comp h.input

omit [IsProbabilityMeasure μ] in
theorem Joint.integrable (h : Joint μ X G Y M N) : Integrable G μ :=
  (h.noise.integrable_comp measurable_id.aestronglyMeasurable).2 Smoothing.first

omit [IsProbabilityMeasure μ] in
theorem Joint.cost (h : Joint μ X G Y M N) : Integrable (fun ω => G ω*Y ω) μ :=
  h.integrable.mul_bdd h.last.measurable.aestronglyMeasurable h.last.bound

theorem exists_joint {P : Columns.Path} {a b : ℝ} (hp : Full P)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ ρ : Measure Static.Triple, IsProbabilityMeasure ρ ∧
      Joint ρ Static.start (fun z => z.1.2) Prod.snd (P.state a) (P.state b) ∧
      Retiming.mass P a b ≤ Cov ρ (fun z => z.1.2) Prod.snd := by
  obtain ⟨ρ,hρ,hx,hy,he,hc⟩ := Static.coupling hp ha hab hb
  exact ⟨ρ,hρ,⟨⟨measurable_fst,hx⟩,⟨measurable_snd,hy⟩,he⟩,hc⟩

end RegularCapacity.Connector
end
