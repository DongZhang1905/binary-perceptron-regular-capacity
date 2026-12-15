import RegularCapacity.Endpoint.Identification

/-!
# High-probability implication for any identified empirical limit

The deterministic clock may vanish on an initial interval. Only its
positive region is used, exhausted by countably many truncations.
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

variable {Ω : ℕ → Type o} {Ξ : ℕ → Type b}
variable [∀ i, MeasurableSpace (Ω i)] [∀ i, MeasurableSpace (Ξ i)]
variable {μ : ∀ i, Measure (Ω i)} {ν : ∀ i, Measure (Ξ i)}
variable [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
variable {g : ∀ i, Ξ i → I i → ℝ} {h : ∀ i, Ξ i → J i → ℝ}
variable {q : ℝ → ℝ → ℝ → ℝ} {z : ℝ → ℝ}

theorem brownian_rate_events
    {Y : ∀ i, ℝ → Ω i → Matrix (I i) (J i) ℝ}
    (hr : TailRates q z) (hn : Tendsto n atTop atTop)
    (hc : ∀ᶠ i in atTop, (Fintype.card (J i) : ℝ) = n i)
    (hm : ∀ᶠ i in atTop, (Fintype.card (I i) : ℝ)/n i ≤ M)
    (hy : ∀ᶠ i in atTop, BrownianInputs (μ i) (Y i))
    (hi : ∀ᶠ i in atTop, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      SpectralInputs (μ i) (normalized (Y i) t) (ν i) (g i) (h i) (n i) M q z) :
    ∃ G, HighProbability μ G ∧ ∀ (r : ℕ → ℕ), Tendsto r atTop atTop →
      ∀ ω : ∀ i, Ω (r i), (∀ᶠ i in atTop, ω i ∈ G (r i)) →
      ∀ (m : Measure ℝ) [IsFiniteMeasure m] (p : ℝ → ℝ), Measurable p →
      ∀ R : ℝ → Rates,
        (∀ a > 0, Identifies.{u,v,w} (fun i s => Y (r i) s (ω i)) (n ∘ r)
          (m.restrict {x | a ≤ p x}) R) →
        ∀ᵐ t ∂m, 0 < p t → (R t).a*(R t).cost ≤ (R t).budget := by
  obtain ⟨G,hG,hp⟩ := brownian_partition_events.{u,v,w,o,b} hr hn hc hm hy hi
  refine ⟨G,hG,?_⟩
  intro r ht ω hw m _ p hpm R hR
  have h₀ : ∀ᵐ t ∂m, ∀ k, accuracy k ≤ p t →
      (R t).a*(R t).cost ≤ (R t).budget := by
    apply ae_all_iff.mpr
    intro k
    have hh := PartitionBound.rates (hp r ht ω hw) (hR _ (accuracy_pos k))
    exact (ae_restrict_iff' (measurableSet_le measurable_const hpm)).mp hh
  filter_upwards [h₀] with t hgood
  intro ht'
  obtain ⟨k,hk⟩ := (accuracy_zero.eventually_le_const ht').exists
  exact hgood k hk

end RegularCapacity.Endpoint
end
