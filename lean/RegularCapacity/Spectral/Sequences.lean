import RegularCapacity.Spectral.Events
import RegularCapacity.Spectral.IntervalJoint

/-!
# The joint inequality for adaptive sequences

The error is the positive part of the excess in the integral inequality.
The good events are chosen before the sequence of sample points, intervals,
maps and vectors, and before the sequence of observation times.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Spectral

open Matrix MeasureTheory Filter Topology
universe u v w o b

def intervalError {ι κ T : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [MeasurableSpace T] (μ : Measure T) (n : ℝ) (V : T → Matrix κ (ι × κ) ℝ)
    (A : Matrix ι κ ℝ) (x : κ → ℝ) : ℝ :=
  let P := μ.real Set.univ
  let W := integratedGram μ V
  let R := integratedRow μ n V A x
  let b := integratedDrift μ n V
  max 0 (energy b/(n*P) + avg n (fun i => (max 0
    (√(W.trace/n + energy x/n*P) - √(R i)))^2) - (avg n (fun j => √(W j j)))^2)

variable {I : ℕ → Type u} {J : ℕ → Type v} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
variable [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (J i)]

def JointSequence (A : ∀ i, Matrix (I i) (J i) ℝ) (n : ℕ → ℝ) : Prop :=
  ∀ {T : ℕ → Type w} [∀ i, MeasurableSpace (T i)]
    {m : ∀ i, Measure (T i)} [∀ i, IsFiniteMeasure (m i)]
    {V : ∀ i, T i → Matrix (J i) (I i × J i) ℝ}
    {x : ∀ i, J i → ℝ} {ρ : ℕ → ℝ} {L : ℝ},
    (∀ᶠ i in atTop, SquareIntegrable (m i) (V i) ∧ (m i).real Set.univ ≤ 1 ∧
      0 ≤ ρ i ∧ Bound (integratedGram (m i) (V i)) (ρ i ^ 2) ∧
      (integratedGram (m i) (V i)).trace/n i ≤ L ∧ energy (x i)/n i ≤ L) →
    Tendsto (fun i => ρ i/n i) atTop (𝓝 0) →
    Tendsto (fun i => intervalError (m i) (n i) (V i) (A i) (x i)) atTop (𝓝 0)

variable {n : ℕ → ℝ} {M : ℝ}

theorem joint_sequence {A : ∀ i, Matrix (I i) (J i) ℝ}
    (hn : Tendsto n atTop atTop)
    (hc : ∀ᶠ i in atTop, (Fintype.card (J i) : ℝ) = n i)
    (hm : ∀ᶠ i in atTop, (Fintype.card (I i) : ℝ)/n i ≤ M)
    (h : ∀ L : ℝ, ∀ ε > 0, ∃ τ > 0,
      ∀ᶠ i in atTop, UniformJoint.{u,v,max u v w} (A i) (n i) L τ ε) :
    JointSequence.{u,v,w} A n := by
  intro T _ m _ V x ρ L hb hr
  apply tendsto_order.mpr
  refine ⟨fun a ha => Eventually.of_forall fun _ => ha.trans_le (le_max_left _ _),?_⟩
  intro ε he
  obtain ⟨τ,hτ,hu⟩ := h (max L (√M)) ε he
  filter_upwards [hn.eventually (eventually_gt_atTop 0),hc,hm,hb,
    hr.eventually_le_const hτ,hu] with i hi hcard hratio hdata ht hj
  obtain ⟨hv,hp,hpos,hw,htr,hx⟩ := hdata
  have hK := (Real.sqrt_le_sqrt hratio).trans (le_max_right L _)
  have hf := UniformJoint.interval hj hi hcard hK hv hp hpos ht hw
    (htr.trans (le_max_left _ _)) (x i) (hx.trans (le_max_left _ _))
  exact max_lt he (sub_lt_iff_lt_add'.mpr hf)

variable {Ω : ℕ → Type o} {Ξ : ℕ → Type b}
variable [∀ i, MeasurableSpace (Ω i)] [∀ i, MeasurableSpace (Ξ i)]
variable {μ : ∀ i, Measure (Ω i)} {ν : ∀ i, Measure (Ξ i)}
variable [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
variable {g : ∀ i, Ξ i → I i → ℝ} {h : ∀ i, Ξ i → J i → ℝ}
variable {q : ℝ → ℝ → ℝ → ℝ} {z : ℝ → ℝ}

theorem joint_sequences
    {A : ∀ i, Ω i → Matrix (I i) (J i) ℝ}
    (hr : TailRates q z) (hn : Tendsto n atTop atTop)
    (hc : ∀ᶠ i in atTop, (Fintype.card (J i) : ℝ) = n i)
    (hm : ∀ᶠ i in atTop, (Fintype.card (I i) : ℝ)/n i ≤ M)
    (hi : ∀ᶠ i in atTop, SpectralInputs (μ i) (A i) (ν i) (g i) (h i) (n i) M q z) :
    ∃ G, HighProbability μ G ∧ ∀ (r : ℕ → ℕ), Tendsto r atTop atTop →
      ∀ ω : ∀ i, Ω (r i), (∀ᶠ i in atTop, ω i ∈ G (r i)) →
        JointSequence.{u,v,w} (fun i => A (r i) (ω i)) (n ∘ r) := by
  obtain ⟨G,hG,hu⟩ := joint_events.{u,v,max u v w,o,b} hr hn hc hm hi
  refine ⟨G,hG,?_⟩
  intro r ht ω hω
  apply joint_sequence (hn.comp ht) (ht.eventually hc) (ht.eventually hm)
  intro L ε he
  obtain ⟨τ,hτ,hj⟩ := hu L ε he
  refine ⟨τ,hτ,?_⟩
  filter_upwards [ht.eventually hj,hω] with i hb hw
  exact hb (ω i) hw

theorem brownian_joint_sequences
    {Y : ∀ i, ℝ → Ω i → Matrix (I i) (J i) ℝ}
    (hr : TailRates q z) (hn : Tendsto n atTop atTop)
    (hc : ∀ᶠ i in atTop, (Fintype.card (J i) : ℝ) = n i)
    (hm : ∀ᶠ i in atTop, (Fintype.card (I i) : ℝ)/n i ≤ M)
    (hy : ∀ᶠ i in atTop, BrownianInputs (μ i) (Y i))
    (hi : ∀ᶠ i in atTop, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      SpectralInputs (μ i) (normalized (Y i) t) (ν i) (g i) (h i) (n i) M q z) :
    ∃ G, HighProbability μ G ∧ ∀ (r : ℕ → ℕ), Tendsto r atTop atTop →
      ∀ ω : ∀ i, Ω (r i), (∀ᶠ i in atTop, ω i ∈ G (r i)) →
      ∀ a > 0, ∀ t : ℕ → ℝ, (∀ᶠ i in atTop, t i ∈ Set.Icc a 1) →
        JointSequence.{u,v,w} (fun i => normalized (Y (r i)) (t i) (ω i)) (n ∘ r) := by
  obtain ⟨G,hG,hu⟩ := brownian_joint_events.{u,v,max u v w,o,b} hr hn hc hm hy hi
  refine ⟨G,hG,?_⟩
  intro r ht ω hω a ha t ht'
  apply joint_sequence (hn.comp ht) (ht.eventually hc) (ht.eventually hm)
  intro L ε he
  obtain ⟨τ,hτ,hj⟩ := hu a ha L ε he
  refine ⟨τ,hτ,?_⟩
  filter_upwards [ht.eventually hj,hω,ht'] with i hb hw htime
  exact hb (ω i) hw (t i) htime

end RegularCapacity.Spectral
end
