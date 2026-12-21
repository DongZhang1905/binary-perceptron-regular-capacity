import RegularCapacity.GaussianPath.Process
import RegularCapacity.GaussianPath.Selection
import RegularCapacity.Gordon.Inputs

/-!
# Empirical extraction suffices on a set of uniformly positive probability
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open ProbabilityTheory Obstruction Matrix Spectral Remaining Projection
open scoped Real
universe u v f
variable {S : Type f} [MeasurableSpace S] {μ₀ : Measure S}
variable {F : Information S} {Z : Lp ℝ 2 μ₀} {a : ℝ}
variable {X : ℕ → Experiment.{u}}

/-- The common event can be chosen before the sample sequence, subsequence,
clocks and empirical limits. -/
theorem recover [IsFiniteMeasure μ₀] (F : Information S) (Z : Lp ℝ 2 μ₀)
    (ha : 0 < a) (hr : Regime Gaussian.design a X) :
    ∃ G, HighProbability (fun i => law (X i)) G ∧ ∀ (r : ℕ → ℕ), Tendsto r atTop atTop →
      ∀ ω : ∀ i, Sample (X (r i)), (∀ᶠ i in atTop, ω i ∈ G (r i)) →
      Extracted.{0,0,0,0,0,f} (fun i s => Y (X (r i)) s (ω i))
        (fun i => (X (r i)).n) F Z a → TestR F Z a := by
  let R := max 1 (a+1)
  have hr₁ : 1 ≤ R := le_max_left _ _
  have haR : a < R := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  have hm : ∀ᶠ i in atTop, (Fintype.card (Fin (X i).rows):ℝ)/(X i).n ≤ R := by
    filter_upwards [hr.aspect.eventually (gt_mem_nhds haR)] with i hi
    rw [(X i).card_m]
    exact hi.le
  exact recovery_events.{0,0,0,0,0,0,0,f}
    (Y := fun i => Y (X i)) (M := Gordon.ceiling R 1)
    (ν := fun i => stdGaussian (Gordon.Space (Fin (X i).rows) (Fin (X i).cols)))
    (g := fun i => Gordon.g (X i).n) (h := fun i => Gordon.h (X i).n)
    F Z ha (Gaussian.tail_rates (zero_lt_one.trans_le hr₁) zero_lt_one)
    hr.grows (Eventually.of_forall fun i => (X i).card_n)
    (hm.mono fun _ h => h.trans (le_max_left _ _))
    (Eventually.of_forall fun i => Motion.motion Canonical.observations (X i).n)
    (hm.mono fun i hi t ht => Gordon.inputs (Motion.entries Canonical.observations (X i).n_pos ht.1)
      (X i).n_pos hr₁ zero_lt_one (X i).card_n hi)

def price (e : Experiment.{u}) (ω : Sample e) := e.endpointPrice (Y e 1 ω)

/-- Only the mesh conditions need a positive probability bound. The
endpoint conditions are supplied separately when selecting realizations. -/
def Extract (X : ℕ → Experiment.{u}) (F : Information S) (Z : Lp ℝ 2 μ₀) (a : ℝ) : Prop :=
  ∃ (E : ∀ i, Set (Sample (X i))) (b : ℝ), 0 < b ∧
    (∀ᶠ i in atTop, b ≤ (law (X i)).real (E i)) ∧
    ∀ ω : ∀ i, Sample (X i), (∀ᶠ i in atTop, ω i ∈ E i) →
      Tendsto (fun i => bracket (V (X i) (ω i))/(X i).n) atTop (𝓝 0) →
      Tendsto (fun i => price (X i) (ω i)) atTop (𝓝 0) →
      ∃ r : ℕ → ℕ, Tendsto r atTop atTop ∧
        Extracted.{0,0,0,0,0,f} (fun i s => Y (X (r i)) s (ω (r i)))
          (fun i => (X (r i)).n) F Z a

def Extraction (F : Information S) (Z : Lp ℝ 2 μ₀) (a : ℝ) : Prop :=
  ∀ X : ℕ → Experiment.{u}, Regime Gaussian.design a X →
    Small (fun i => (X i).μ) (fun i => (X i).clippedCost) → Extract X F Z a

variable [IsFiniteMeasure μ₀]

theorem test (ha : 0 < a) (hr : Regime Gaussian.design a X) (he : Extract X F Z a)
    (hc : Small (fun i => (X i).μ) (fun i => (X i).clippedCost)) : TestR F Z a := by
  obtain ⟨G,hG,hrec⟩ := recover F Z ha hr
  obtain ⟨E,b,hb,hE,hcomp⟩ := he
  have hp : Small (fun i => law (X i)) (fun i => price (X i)) :=
    cost_small (fun i => endpoint _ (hr.mem i)) hc
  obtain ⟨ω,hw,hs⟩ := choose_cost hb hE hG hp
  obtain ⟨r,ht,hex⟩ := hcomp ω (hw.mono fun _ h => h.2) (vanishes hr ω) hs
  exact hrec r ht (fun i => ω (r i)) (ht.eventually (hw.mono fun _ h => h.1)) hex

theorem exclude (ha : 0 < a) (ht : ¬TestR F Z a) (he : Extraction.{u,f} F Z a) :
    Excluded Gaussian.design.{u} a := by
  intro X hr hc
  exact ht (test ha hr (he X hr hc) hc)

end RegularCapacity.GaussianPath
end
