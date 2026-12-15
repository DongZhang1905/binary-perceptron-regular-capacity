import RegularCapacity.Endpoint.Restriction

/-!
# A common event for weighted clock partitions

One path property applies to any family of partitions satisfying the
stated clock and oscillation bounds. The covariance assumption concerns
the entire path. Each block uses a restriction of its time measure.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Endpoint

open Spectral

open Matrix MeasureTheory Filter Topology
universe u v w o b
variable {I : ℕ → Type u} {J : ℕ → Type v} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
variable [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (J i)]
variable {n : ℕ → ℝ} {M : ℝ}

def PartitionBound (Y : ∀ i, ℝ → Matrix (I i) (J i) ℝ) (n : ℕ → ℝ) : Prop :=
  ∀ {H : ℕ → Type} [∀ k, Fintype (H k)] {S : Type w} [MeasurableSpace S]
    {ν : ℕ → Measure S} {V : ∀ i, S → Matrix (J i) (I i × J i) ℝ}
    {b : ∀ k, H k → ∀ i, Block (I i) (J i) S}
    {w : ∀ k, H k → ℝ} {C u a D K B : ℝ} {ρ : ℕ → ℝ},
    0 < a → 0 ≤ D → 0 ≤ K → 0 ≤ B →
    (∀ k j, 0 ≤ w k j) →
    (∀ᶠ r in refineLimit, ∑ j, w r.1 j*(b r.1 j r.2).mass (n r.2) ≤ C) →
    (∀ δ > 0, ∀ᶠ r in refineLimit, ∀ j, (b r.1 j r.2).Controls (n r.2) a D K B δ) →
    (∀ᶠ r in refineLimit, ∀ j, let f := b r.1 j r.2
      f.μ ≤ ν r.2 ∧ f.V = V r.2 ∧ f.p ≤ 1 ∧ f.A = Y r.2 f.p) →
    (∀ᶠ i in atTop, SquareIntegrable (ν i) (V i) ∧ 0 ≤ ρ i ∧
      Bound (integratedGram (ν i) (V i)) (ρ i^2)) →
    Tendsto (fun i => ρ i/n i) atTop (𝓝 0) →
    Tendsto (fun r : ℕ × ℕ => ∑ j, w r.1 j*(b r.1 j r.2).test (n r.2))
      refineLimit (𝓝 u) → u ≤ 0

theorem partition_bound {Y : ∀ i, ℝ → Matrix (I i) (J i) ℝ}
    (hn : Tendsto n atTop atTop) (hM : 0 ≤ M)
    (hm : ∀ᶠ i in atTop, (Fintype.card (I i) : ℝ)/n i ≤ M)
    (h : ∀ a > 0, ∀ t : ℕ → ℝ, (∀ᶠ i in atTop, t i ∈ Set.Icc a 1) →
      JointSequence.{u,v,w} (fun i => (√(t i))⁻¹ • Y i (t i)) n) :
    PartitionBound.{u,v,w} Y n := by
  intro H _ S _ ν V b weight C u a D K B ρ ha hD hK hB hw hc hb hpath hV hr ht
  apply block_limit (b := b) hn ha hD hK hB hM hm hw hc _ hb _ hr ht
  · filter_upwards [eventually_curry_iff.mp (hb 1 zero_lt_one),
      eventually_curry_iff.mp hpath] with k hbk hpk
    intro j T _ m _ F x η L hf hη
    have hj := h a ha (fun i => (b k j i).p)
      ((hbk.and hpk).mono (fun i hi => ⟨(hi.1 j).clock,(hi.2 j).2.2.1⟩)) hf hη
    apply hj.congr'
    filter_upwards [hpk] with i hi
    simp only [Block.design,(hi j).2.2.2]
  · have hi : ∀ᶠ r in refineLimit, SquareIntegrable (ν r.2) (V r.2) ∧ 0 ≤ ρ r.2 ∧
        Bound (integratedGram (ν r.2) (V r.2)) (ρ r.2^2) :=
      eventually_curry_iff.mpr (Eventually.of_forall fun _ => hV)
    filter_upwards [hpath,hi] with r hp h₀
    intro j
    rw [(hp j).2.1]
    exact ⟨h₀.2.1,gram_restrict (hp j).1 h₀.1 h₀.2.1 h₀.2.2⟩

variable {Ω : ℕ → Type o} {Ξ : ℕ → Type b}
variable [∀ i, MeasurableSpace (Ω i)] [∀ i, MeasurableSpace (Ξ i)]
variable {μ : ∀ i, Measure (Ω i)} {ν : ∀ i, Measure (Ξ i)}
variable [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
variable {g : ∀ i, Ξ i → I i → ℝ} {h : ∀ i, Ξ i → J i → ℝ}
variable {q : ℝ → ℝ → ℝ → ℝ} {z : ℝ → ℝ}

theorem brownian_partition_events
    {Y : ∀ i, ℝ → Ω i → Matrix (I i) (J i) ℝ}
    (hr : TailRates q z) (hn : Tendsto n atTop atTop)
    (hc : ∀ᶠ i in atTop, (Fintype.card (J i) : ℝ) = n i)
    (hm : ∀ᶠ i in atTop, (Fintype.card (I i) : ℝ)/n i ≤ M)
    (hy : ∀ᶠ i in atTop, BrownianInputs (μ i) (Y i))
    (hi : ∀ᶠ i in atTop, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      SpectralInputs (μ i) (normalized (Y i) t) (ν i) (g i) (h i) (n i) M q z) :
    ∃ G, HighProbability μ G ∧ ∀ (r : ℕ → ℕ), Tendsto r atTop atTop →
      ∀ ω : ∀ i, Ω (r i), (∀ᶠ i in atTop, ω i ∈ G (r i)) →
        PartitionBound.{u,v,w} (fun i s => Y (r i) s (ω i)) (n ∘ r) := by
  have hm' : 0 ≤ M := by
    obtain ⟨i,hpos,hmi⟩ := ((hn.eventually (eventually_gt_atTop 0)).and hm).exists
    exact le_trans (by positivity) hmi
  obtain ⟨G,hG,hp⟩ := brownian_joint_sequences.{u,v,w,o,b} hr hn hc hm hy hi
  refine ⟨G,hG,?_⟩
  intro r ht ω hw
  apply partition_bound (Y := fun i s => Y (r i) s (ω i))
    (hn.comp ht) hm' (ht.eventually hm)
  intro a ha t htime
  exact hp r ht ω hw a ha t htime

end RegularCapacity.Endpoint
end
