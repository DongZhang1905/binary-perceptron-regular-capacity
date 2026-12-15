import RegularCapacity.Polarization.Endpoint

/-!
# A common conull set for the two-point slope inequalities
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Polarization

open MeasureTheory Filter Topology Set
open ProbabilityTheory
variable {x y a b : ℝ}

theorem gap (h : slope x y a b) :
    x+a ≤ y+b+max 0 (x-y) ∧ y+b ≤ x+a+max 0 (y-x) := by
  unfold slope at h
  grind

/-- The intermediary observation has full support. A continuous bound
holding almost everywhere therefore also holds when it equals x. -/
theorem through {c : ℝ} (h : ∀ᵐ z : ℝ, c ≤ max 0 (x-z)+max 0 (z-y)) :
    c ≤ max 0 (x-y) := by
  let s := {z : ℝ | ¬ c ≤ max 0 (x-z)+max 0 (z-y)}
  have ho : IsOpen s := by
    simp only [s,not_le]
    exact isOpen_lt (by fun_prop) continuous_const
  by_contra he
  have hx : x ∈ s := by simpa [s] using he
  exact (ho.measure_pos volume ⟨x,hx⟩).ne' (ae_iff.mp h)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {X U : Ω → ℝ} {q : NNReal}

theorem conull (hp : 0 < q) (hx : HasLaw X (gaussianReal 0 q) μ)
    (hn : ∀ᵐ ω ∂μ, 0 ≤ U ω)
    (hu : ∀ᵐ w ∂μ.prod μ, slope (X w.1) (X w.2) (U w.1-X w.1) (U w.2-X w.2)) :
    ∃ S : Set Ω, (∀ᵐ ω ∂μ, ω ∈ S) ∧ (∀ ω ∈ S, 0 ≤ U ω) ∧
      ∀ i ∈ S, ∀ j ∈ S, U i ≤ U j+max 0 (X i-X j) := by
  have := hx.isProbabilityMeasure
  let S := {ω | 0 ≤ U ω ∧ ∀ᵐ η ∂μ, slope (X ω) (X η) (U ω-X ω) (U η-X η)}
  refine ⟨S,hn.and (Measure.ae_ae_of_ae_prod hu),fun _ hi => hi.1,?_⟩
  intro i hi j hj
  suffices h : U i-U j ≤ max 0 (X i-X j) by linarith only [h]
  apply through
  apply (gaussianReal_absolutelyContinuous' 0 hp.ne').ae_le
  change ∀ᵐ z ∂gaussianReal 0 q, U i-U j ≤ max 0 (X i-z)+max 0 (z-X j)
  rw [← hx.map_eq]
  apply (ae_map_iff hx.aemeasurable (p := fun z => U i-U j ≤ max 0 (X i-z)+max 0 (z-X j))
    (measurableSet_le measurable_const (by fun_prop))).mpr
  filter_upwards [hi.2,hj.2] with k h₁ h₂
  linarith only [(gap h₁).1,(gap h₂).2]

end RegularCapacity.Polarization
end
