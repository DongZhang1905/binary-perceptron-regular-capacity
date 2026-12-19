import RegularCapacity.Gordon.Compact

/-!
# One-sided Gaussian min-max comparison with a scalar sign correction
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Gordon

open MeasureTheory Filter Topology Set
open ProbabilityTheory
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem twice (u : E) {S T : Set E} (ht : MeasurableSet T)
    (h : ∀ z ∈ S, z ∈ T ∨ flip u z ∈ T) :
    (stdGaussian E).real S ≤ 2 * (stdGaussian E).real T := by
  have hp : MeasurePreserving (flip u) (stdGaussian E) (stdGaussian E) :=
    ⟨(flip u).continuous.measurable,stdGaussian_map _⟩
  have hs : S ⊆ T ∪ (flip u ⁻¹' T) := h
  apply (measureReal_mono hs).trans
  apply (measureReal_union_le _ _).trans
  rw [hp.measureReal_preimage ht.nullMeasurableSet,two_mul]

variable {V W D Ω : Type*} [TopologicalSpace D] [MeasurableSpace D] [BorelSpace D]
  [MeasurableSpace Ω] {μ : Measure Ω} {ν : Measure D}
  {P A : V → W → E} {b : V → W → ℝ}
  {X : D → V → W → ℝ} {Y : Ω → D} {Z : E → D}

/-- Transfer to any realization of the primary data. Only finitely many constraints
are tested at once, so the original event need not be assumed measurable. -/
theorem transfer [Finite W] (h : Ordered P A) (b : V → W → ℝ)
    (hy : HasLaw Y ν μ) (hz : HasLaw Z ν (stdGaussian E))
    (hx : ∀ i j, Continuous (fun d => X d i j))
    (u : E) (hf : ∀ z, Z (flip u z) = Z z)
    (hp : ∀ z, ⟪u,z⟫ ≤ 0 → ∀ i j, ⟪P i j,z⟫ + b i j ≤ X (Z z) i j) :
    μ.real (bad fun ω => X (Y ω)) ≤
      2 * (stdGaussian E).real (bad fun z i j => ⟪A i j,z⟫ + b i j) := by
  let _ := Fintype.ofFinite W
  have hm := (bad_open hx).measurableSet
  have he : μ.real (bad fun ω => X (Y ω)) = (stdGaussian E).real (bad fun z => X (Z z)) :=
    (hy.measureReal_eq hm).trans (hz.measureReal_eq hm).symm
  rw [he]
  refine le_trans (twice u (bad_open (X := fun z i j => ⟪P i j,z⟫ + b i j)
    (fun i j => (continuous_const.inner continuous_id).add continuous_const)).measurableSet ?_)
      (mul_le_mul_of_nonneg_left (rows h b) (by norm_num))
  rintro z ⟨i,hi⟩
  rcases le_total ⟪u,z⟫ 0 with h₀|h₀
  · exact Or.inl ⟨i,fun j => (hp z h₀ i j).trans_lt (hi j)⟩
  right
  refine ⟨i,fun j => ?_⟩
  have he' := hp (flip u z) (by rw [flip_dot]; exact neg_nonpos.mpr h₀) i j
  rw [hf] at he'
  exact he'.trans_lt (hi j)

theorem compare [IsFiniteMeasure μ] [TopologicalSpace V] [CompactSpace V]
    (h : Ordered P A) (b : V → W → ℝ)
    (hy : HasLaw Y ν μ) (hz : HasLaw Z ν (stdGaussian E))
    (hx : ∀ i j, Continuous (fun d => X d i j))
    (u : E) (hf : ∀ z, Z (flip u z) = Z z)
    (hp : ∀ z, ⟪u,z⟫ ≤ 0 → ∀ i j, ⟪P i j,z⟫ + b i j ≤ X (Z z) i j)
    (ha : ∀ j, Continuous (fun p : E × V => ⟪A p.2 j,p.1⟫ + b p.2 j)) :
    μ.real (bad fun ω => X (Y ω)) ≤
      2 * (stdGaussian E).real (weak fun z i j => ⟪A i j,z⟫ + b i j) := by
  rw [mul_comm,← div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  apply columns (X := fun z i j => ⟪A i j,z⟫ + b i j) ha
  intro s
  have h' : Ordered (fun i (j : s) => P i j) (fun i (j : s) => A i j) :=
    ⟨fun i j k l => h.orth i j k l,fun i j k l => h.cross i j k l,
      fun i j l => h.same i j l⟩
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm]
  refine le_trans (measureReal_mono ?_) (transfer (X := fun d i (j : s) => X d i j)
    h' (fun i j => b i j) hy hz (fun i j => hx i j) u hf (fun z hs i j => hp z hs i j))
  rintro ω ⟨i,hi⟩
  exact ⟨i,fun j => hi j⟩

end RegularCapacity.Gordon
end
