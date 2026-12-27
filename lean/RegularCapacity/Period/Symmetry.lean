import RegularCapacity.Period.Match

/-!
# Separate row and column permutation symmetry of the initialization
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Period

open MeasureTheory Filter Topology Set
open Matrix Sampling Spectral Readout Replacement Empirical Obstruction Precision
open scoped Real
variable {n w l p q m k : ℕ} {a δ ε c M L K b : ℝ}
variable {e f : Tape k p q} (σ : Equiv.Perm (Fin p)) (τ : Equiv.Perm (Fin q)) {s : Side}

def reorder (A : Rect p q) : Rect p q := fun i j => A (σ i) (τ j)

theorem reorder_meas : Measurable (reorder σ τ) :=
  Measurable.of_eval fun i => Measurable.of_eval fun j =>
    (measurable_pi_apply (τ j)).comp (measurable_pi_apply (σ i))

theorem reorder_law :
    MeasurePreserving (reorder σ τ) (matrixLaw p q) (matrixLaw p q) := by
  refine ⟨reorder_meas _ _,(Measure.pi_eq ?_).symm⟩
  intro U hU
  let r : Vec q → Vec q := fun x => x ∘ τ
  have hr : MeasurePreserving r (gauss q) (gauss q) := by
    have hm : Measurable r := Measurable.of_eval fun j => measurable_pi_apply (τ j)
    refine ⟨hm,(Measure.pi_eq ?_).symm⟩
    intro S hS
    have he : r ⁻¹' (univ.pi S) = univ.pi (fun j => S (τ.symm j)) := by
      ext x
      simp only [Set.mem_preimage,Set.mem_pi,mem_univ,true_implies,r,Function.comp_apply]
      constructor
      · intro h j; simpa using h (τ.symm j)
      intro h j; exact (congrArg (fun i => x (τ j) ∈ S i) (τ.symm_apply_apply j)).mp (h (τ j))
    rw [Measure.map_apply hm (MeasurableSet.univ_pi hS),he,gauss,Measure.pi_pi]
    exact Equiv.prod_comp τ.symm (fun j => Smoothing.normal (S j))
  have he : reorder σ τ ⁻¹' (univ.pi U) = univ.pi (fun i => r ⁻¹' U (σ.symm i)) := by
    ext x
    change (∀ i ∈ univ, r (x (σ i)) ∈ U i) ↔ ∀ j ∈ univ, r (x j) ∈ U (σ.symm j)
    constructor
    · intro h j _; simpa using h (σ.symm j) (mem_univ _)
    intro h j _; exact (congrArg (fun i => r (x (σ j)) ∈ U i)
      (σ.symm_apply_apply j)).mp (h (σ j) (mem_univ _))
  rw [Measure.map_apply (reorder_meas _ _) (MeasurableSet.univ_pi hU),he,matrixLaw,Measure.pi_pi]
  simp_rw [hr.measure_preimage ((hU _).nullMeasurableSet)]
  exact Equiv.prod_comp σ.symm (fun j => gauss q (U j))

theorem multiplication (A : Rect p q) (x : Vec q) (N : ℝ) :
    scaled N (reorder σ τ A) *ᵥ (x ∘ τ) = (scaled N A *ᵥ x) ∘ σ := by
  ext i
  exact Equiv.sum_comp τ (fun j => scaled N A (σ i) j*x j)

theorem eval_eq (P : Code k s) (e : Tape k p q) (A : Rect p q) (N : ℝ) :
    Readout.eval (shuffle σ τ e) (scaled N (reorder σ τ A)) P =
      Readout.eval e (scaled N A) P ∘ order σ τ s := by
  induction P with
  | one => rfl
  | aux j => exact shuffle_eq _ _ _ _ _
  | add _ _ h₁ h₂ => rw [Readout.eval,Readout.eval,h₁,h₂];rfl
  | scale _ _ h => rw [Readout.eval,Readout.eval,h];rfl
  | pos _ h => rw [Readout.eval,Readout.eval,h];rfl
  | mul _ h => rw [Readout.eval,Readout.eval,h]; exact multiplication _ _ _ _ _
  | trans _ h =>
    rw [Readout.eval,Readout.eval,h]
    exact multiplication τ σ (Replacement.flip A) _ N

theorem shuffle_loss (P : Code k s) (z : Raw k p q) :
    rms q (output P (shuffle σ τ z.1,reorder σ τ z.2)) = rms q (output P z) := by
  rw [output,output,eval_eq,rms,rms,length_perm]

theorem shuffle_good (P : Code k .col) (b : ℚ) (z : Raw k p q) (ε : ℝ) :
    good b ε P (shuffle σ τ z.1,reorder σ τ z.2) ↔ good b ε P z := by
  rw [Probe.measured,Probe.measured,shuffle_loss σ τ _ z,shuffle_loss σ τ _ z]

end RegularCapacity.Period
end

/-!
# Condition on the tape before changing coordinates
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Period

open MeasureTheory Filter Topology Set
open Matrix Sampling Spectral Readout Replacement Empirical Obstruction Precision
open scoped Real
variable {n w l p q m k : ℕ} {a δ ε c M L K b : ℝ}
variable {e f : Tape k p q} (σ : Equiv.Perm (Fin p)) (τ : Equiv.Perm (Fin q)) {s : Side}

/-- The transformation can depend arbitrarily on the first coordinate.
We only use the measure of each section. -/
theorem sections {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {P : Ξ × Ω → Prop} {Q : Ω → Prop} (hm : MeasurableSet {x | Q x})
    (h : ∀ e, ∃ f, MeasurePreserving f μ μ ∧ ∀ x, P (e,x) → Q (f x)) :
    risk μ Q ≤ risk (ν.prod μ) P := by
  let S := toMeasurable (ν.prod μ) {x | ¬ P x}
  have hs : MeasurableSet S := measurableSet_toMeasurable _ _
  have hl (e : Ξ) : μ {x | ¬ Q x} ≤ μ (Prod.mk e ⁻¹' S) := by
    obtain ⟨f,hf,he⟩ := h e
    change μ {x | Q x}ᶜ ≤ _
    rw [← hf.measure_preimage hm.compl.nullMeasurableSet]
    exact measure_mono fun x hx => subset_toMeasurable _ _ fun hp => hx (he x hp)
  have ht : μ {x | ¬ Q x} ≤ (ν.prod μ) S := by
    rw [Measure.prod_apply hs]
    calc
      _ = ∫⁻ _ : Ξ, μ {x | ¬ Q x} ∂ν := by simp
      _ ≤ _ := lintegral_mono hl
  unfold S at ht
  rw [measure_toMeasurable] at ht
  exact ENNReal.toReal_mono (measure_ne_top _ _) ht

theorem exists_section {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {P : Ω → Prop} (h : risk μ P < 1) : ∃ x, P x := by
  by_contra! hn
  simp [risk,hn] at h

theorem accurate_back (σ : Equiv.Perm (Fin p)) (τ : Equiv.Perm (Fin q))
    {e f : Tape k p q} (h : AccurateSeed δ (shuffle σ τ e) f) :
    AccurateSeed δ e (shuffle σ.symm τ.symm f) := by
  intro s j
  have ht := h s j
  rw [shuffle_eq] at ht ⊢
  rw [← gap_perm (order σ τ s)]
  have he : (seed f s j ∘ order σ.symm τ.symm s) ∘ order σ τ s = seed f s j := by
    ext i
    cases s
    · exact congrArg (seed f .row j) (σ.symm_apply_apply i)
    exact congrArg (seed f .col j) (τ.symm_apply_apply i)
  rw [he]
  exact ht

theorem seed_cost {A : Rect p q} (hr : Extension.Region K M e (scaled q (A : Rect p q)))
    (he : AccurateSeed δ e f) (ht : δ ≤ 1) :
    Hybrids.Allows (M+1) f := by
  refine ⟨hr.aspect.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)),
    fun s j => ?_⟩
  have hh := near_length (seed f s j) (seed e s j)
  rw [gap_comm] at hh
  linarith only [hr.seed_bound s j,hh,he s j,mul_le_mul_of_nonneg_right ht (Real.sqrt_nonneg (q:ℝ))]

end RegularCapacity.Period
end
