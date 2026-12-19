import RegularCapacity.Gordon.Inputs
import RegularCapacity.Spectral.Sequences

/-!
# Joint drift and row variance for arbitrary choices on a common Gaussian event
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Gordon

open MeasureTheory Filter Topology Set
open ProbabilityTheory Spectral Matrix Gaussian
universe u v w o
variable {I : ℕ → Type u} {J : ℕ → Type v} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (J i)]
  {Ω : ℕ → Type o} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (μ i)] {n : ℕ → ℝ} {R : ℝ}

/-- The probability event is fixed before all interval lengths, vectors and integrands. -/
theorem interval {A : ∀ i, Ω i → Matrix (I i) (J i) ℝ}
    (hn : Tendsto n atTop atTop) (hr : 1 ≤ R)
    (hc : ∀ᶠ i in atTop, (Fintype.card (J i):ℝ) = n i)
    (hm : ∀ᶠ i in atTop, (Fintype.card (I i):ℝ)/n i ≤ R)
    (ha : ∀ᶠ i in atTop, Entries (μ i) (A i) (n i)) :
    ∃ G, HighProbability μ G ∧ ∀ (r : ℕ → ℕ), Tendsto r atTop atTop →
      ∀ ω : ∀ i, Ω (r i), (∀ᶠ i in atTop, ω i ∈ G (r i)) →
        JointSequence.{u,v,w} (fun i => A (r i) (ω i)) (n ∘ r) := by
  refine joint_sequences (ν := fun i => stdGaussian (Space (I i) (J i)))
    (g := fun i => g (n i)) (h := fun i => h (n i))
    (tail_rates (zero_lt_one.trans_le hr) zero_lt_one) hn hc
    (hm.mono (fun _ h => h.trans (le_max_left R (level R 1 1)))) ?_
  filter_upwards [hn.eventually (eventually_gt_atTop (0:ℝ)),hc,hm,ha] with i h₁ h₂ h₃ h₄
  exact inputs h₄ h₁ hr zero_lt_one h₂ h₃

theorem path {Y : ∀ i, ℝ → Ω i → Matrix (I i) (J i) ℝ}
    (hn : Tendsto n atTop atTop) (hr : 1 ≤ R)
    (hc : ∀ᶠ i in atTop, (Fintype.card (J i):ℝ) = n i)
    (hm : ∀ᶠ i in atTop, (Fintype.card (I i):ℝ)/n i ≤ R)
    (hy : ∀ᶠ i in atTop, BrownianInputs (μ i) (Y i))
    (ha : ∀ᶠ i in atTop, ∀ t ∈ Ioc (0:ℝ) 1, Entries (μ i) (normalized (Y i) t) (n i)) :
    ∃ G, HighProbability μ G ∧ ∀ (r : ℕ → ℕ), Tendsto r atTop atTop →
      ∀ ω : ∀ i, Ω (r i), (∀ᶠ i in atTop, ω i ∈ G (r i)) →
      ∀ a > 0, ∀ t : ℕ → ℝ, (∀ᶠ i in atTop, t i ∈ Icc a 1) →
        JointSequence.{u,v,w} (fun i => normalized (Y (r i)) (t i) (ω i)) (n ∘ r) := by
  refine brownian_joint_sequences (ν := fun i => stdGaussian (Space (I i) (J i)))
    (g := fun i => g (n i)) (h := fun i => h (n i))
    (tail_rates (zero_lt_one.trans_le hr) zero_lt_one) hn hc
    (hm.mono (fun _ h => h.trans (le_max_left R (level R 1 1)))) hy ?_
  filter_upwards [hn.eventually (eventually_gt_atTop (0:ℝ)),hc,hm,ha] with i h₁ h₂ h₃ h₄
  exact fun t ht => inputs (h₄ t ht) h₁ hr zero_lt_one h₂ h₃

end RegularCapacity.Gordon
end
