import RegularCapacity.Obstruction.Transport

/-!
# Connecting the separation argument to the matrix endpoint reduction
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Obstruction

open Matrix MeasureTheory Filter Topology
open Spectral

open ProbabilityTheory Remaining Projection Set

universe u f
variable {S : Type f} [MeasurableSpace S] {μ₀ : Measure S}
variable {F : Information S} {Z : Lp ℝ 2 μ₀} {a : ℝ}
variable {C : Experiment.{u} → Prop} {X : ℕ → Experiment.{u}}

/-- Y has entries scaled by 1/√n. Its endpoint need only match the
design in law. V differentiates the averaged output in raw coordinates. -/
structure Lift (X : ℕ → Experiment.{u}) (F : Information S) (Z : Lp ℝ 2 μ₀) (a : ℝ) where
  Ω : ℕ → Type
  [meas : ∀ i, MeasurableSpace (Ω i)]
  μ : ∀ i, Measure (Ω i)
  [prob : ∀ i, IsProbabilityMeasure (μ i)]
  Y : ∀ i, ℝ → Ω i → (X i).Mat
  law : ∀ i, IdentDistrib (X i).D (Y i 1) (X i).μ (μ i)
  measurable : ∀ i, Measurable (Y i 1)
  motion : ∀ᶠ i in atTop, BrownianInputs (μ i) (Y i)
  V : ∀ i, Ω i → ℝ → (X i).Diff
  power : ∀ i, ∀ᵐ ω ∂μ i, ∀ y, AEStronglyMeasurable
    (fun s => energy ((V i ω s)ᵀ *ᵥ y)) (volume.restrict (Ioo (0:ℝ) 1))
  derivative : ∀ i, ∀ᵐ ω ∂μ i, ∀ᵐ s ∂volume.restrict (Ioo (0:ℝ) 1),
    JacobianAt (average (μ i) (fun ω' => (√(1-s)*√(X i).n) • Y i 1 ω')
      (X i).n (X i).F) (√(X i).n • Y i s ω) (V i ω s)
  Ξ : ℕ → Type
  [aux : ∀ i, MeasurableSpace (Ξ i)]
  ν : ∀ i, Measure (Ξ i)
  [auxProb : ∀ i, IsProbabilityMeasure (ν i)]
  g : ∀ i, Ξ i → Fin (X i).rows → ℝ
  h : ∀ i, Ξ i → Fin (X i).cols → ℝ
  q : ℝ → ℝ → ℝ → ℝ
  z : ℝ → ℝ
  M : ℝ
  cap : a < M
  rates : TailRates q z
  atTime : ∀ᶠ i in atTop, ∀ t ∈ Ioc (0:ℝ) 1,
    SpectralInputs (μ i) (normalized (Y i) t) (ν i) (g i) (h i) (X i).n M q z
  extract : Compactness.{0,0,0,0,0,0,f} μ Y (fun i => (X i).n)
    (fun i ω => bracket (V i ω)/(X i).n)
    (fun i ω => (X i).endpointPrice (Y i 1 ω)) F Z a

attribute [instance] Lift.meas Lift.prob Lift.aux Lift.auxProb

theorem Lift.controlled (P : Lift X F Z a) (i : ℕ) :
    ∀ᵐ ω ∂P.μ i, Controlled (P.V i ω) (X i).L := by
  filter_upwards [P.power i,P.derivative i] with ω hm hd
  refine controlled_of_average (μ := P.μ i) (X i).n_pos (X i).nonneg (X i).lip hm
    (D := fun s ω' => (√(1-s)*√(X i).n) • P.Y i 1 ω')
    (X := fun s => √(X i).n • P.Y i s ω) ?_
  exact hd.mono fun s hs => ⟨(continuous_const_smul _).measurable.comp (P.measurable i),hs⟩

variable [IsFiniteMeasure μ₀]

theorem Lift.test (P : Lift X F Z a) (ha : 0 < a) (hr : Regime C a X)
    (hc : Small (fun i => (X i).μ) (fun i => (X i).clippedCost)) : TestR F Z a := by
  have hm := hr.aspect.eventually (gt_mem_nhds P.cap)
  refine endpoint_reduction ha P.rates hr.grows (.of_forall fun i => (X i).card_n)
    ?_ P.motion P.atTime P.extract (bracket_small hr P.controlled) ?_
  · filter_upwards [hm] with i hi
    rw [(X i).card_m]
    exact hi.le
  · exact cost_small P.law hc

def Lifts (C : Experiment.{u} → Prop) (F : Information S) (Z : Lp ℝ 2 μ₀) (a : ℝ) :=
  ∀ X, Regime C a X → Nonempty (Lift X F Z a)

theorem exclude (ha : 0 < a) (ht : ¬TestR F Z a) (hl : Lifts C F Z a) :
    Excluded C a := by
  intro X hr hc
  obtain ⟨P⟩ := hl X hr
  exact ht (P.test ha hr hc)

end RegularCapacity.Obstruction
end
