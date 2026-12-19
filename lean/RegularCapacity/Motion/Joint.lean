import RegularCapacity.Motion.Version
import RegularCapacity.Gordon.Interval

/-!
# A common spectral event for any independent family of scalar Brownian motions
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Motion

open MeasureTheory Filter Topology Set
open ProbabilityTheory Spectral Canonical
open scoped Real
universe u v w o
variable {I : ℕ → Type u} {J : ℕ → Type v} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (J i)] {n : ℕ → ℝ} {R : ℝ}

/-- The quantifier over times follows the choice of a sample sequence. -/
theorem canonical_joint (hn : Tendsto n atTop atTop) (hr : 1 ≤ R)
    (hc : ∀ᶠ i in atTop, (Fintype.card (J i):ℝ) = n i)
    (hm : ∀ᶠ i in atTop, (Fintype.card (I i):ℝ)/n i ≤ R) :
    ∃ G, HighProbability (fun i => copies (I i × J i) law) G ∧
      ∀ (r : ℕ → ℕ), Tendsto r atTop atTop →
      ∀ ω : ∀ i, I (r i) × J (r i) → Paths, (∀ᶠ i in atTop, ω i ∈ G (r i)) →
      ∀ a > 0, ∀ t : ℕ → ℝ, (∀ᶠ i in atTop, t i ∈ Icc a 1) →
        JointSequence.{u,v,w} (fun i =>
          normalized (Y observations (n (r i))) (t i) (ω i)) (n ∘ r) := by
  refine Gordon.path.{u,v,w,max u v} (Ω := fun i => I i × J i → Paths) (μ := fun i => copies (I i × J i) law)
    (Y := fun i => Y observations (n i)) hn hr hc hm
    (Eventually.of_forall fun i => motion (ι := I i) (κ := J i) observations (n i)) ?_
  filter_upwards [hn.eventually (eventually_gt_atTop (0:ℝ))] with i hi
  exact fun t ht => entries observations hi ht.1

variable {Ω : ℕ → Type o} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (μ i)]
  {W : ∀ i, I i × J i → NNReal → Ω i → ℝ}

def design {ι κ D : Type*} (W : ι × κ → NNReal → D → ℝ) (n t : ℝ) (z : D) :=
  Matrix.of fun i j => (√t)⁻¹ * ((√n)⁻¹ * W (i,j) t.toNNReal z)

theorem joint (hn : Tendsto n atTop atTop) (hr : 1 ≤ R)
    (hc : ∀ᶠ i in atTop, (Fintype.card (J i):ℝ) = n i)
    (hm : ∀ᶠ i in atTop, (Fintype.card (I i):ℝ)/n i ≤ R)
    (hw : ∀ i, Independent (μ i) (W i)) :
    ∃ G, HighProbability μ G ∧ ∀ (r : ℕ → ℕ), Tendsto r atTop atTop →
      ∀ ω : ∀ i, Ω (r i), (∀ᶠ i in atTop, ω i ∈ G (r i)) →
      ∀ a > 0, ∀ t : ℕ → ℝ, (∀ᶠ i in atTop, t i ∈ Icc a 1) →
        JointSequence.{u,v,w} (fun i => design (W (r i)) (n (r i)) (t i) (ω i)) (n ∘ r) := by
  obtain ⟨G,hG,hj⟩ := canonical_joint.{u,v,w} hn hr hc hm
  choose S hs hfull he using fun i => (hw i).version
  let A := fun i => samplePath (W i) ⁻¹' G i ∩ S i
  refine ⟨A,⟨fun i => (((hw i).array_law.measurable (hG.1 i)).inter (hs i)),?_⟩,?_⟩
  · refine hG.2.congr (fun i => ?_)
    rw [← (hw i).array_law.measureReal_preimage (hG.1 i).compl.nullMeasurableSet]
    apply measureReal_congr
    filter_upwards [hfull i] with z hz
    simp [A,hz]
  intro r ht ω hω a ha t htime
  have he' : ∀ᶠ i in atTop, design (W (r i)) (n (r i)) (t i) (ω i) =
      normalized (Y observations (n (r i))) (t i) (samplePath (W (r i)) (ω i)) := by
    filter_upwards [hω] with i hi
    ext j k
    simp only [normalized,Y,Matrix.smul_apply,smul_eq_mul,pack,Matrix.of_apply,
      collect,X,he (r i) (ω i) hi.2,design]
  have h : JointSequence.{u,v,w} (fun i =>
      normalized (Y observations (n (r i))) (t i) (samplePath (W (r i)) (ω i))) (n ∘ r) :=
    hj r ht (fun i => samplePath (W (r i)) (ω i)) (hω.mono fun _ h => h.1)
      a ha t htime
  intro T _ m _ V x ρ L hb hl
  refine (h (T := T) (m := m) (V := V) (x := x) (ρ := ρ) (L := L) hb hl).congr' ?_
  filter_upwards [he'] with i hi
  rw [hi]

end RegularCapacity.Motion
end
