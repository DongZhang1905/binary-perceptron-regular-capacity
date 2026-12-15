import RegularCapacity.Spectral.Maximal
import RegularCapacity.Spectral.MatrixPath

/-!
# Matrix Brownian motion away from time zero

Write Y for the Brownian matrix divided by √n. For observation at
time t the coefficient is Y(t) / √t. The modulus below controls both
the increment and the change of the normalization.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Spectral

open Matrix

variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]

open MeasureTheory ProbabilityTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {a b M s t d : ℝ} {A B : Matrix ι κ ℝ}

theorem Bound.smul (h : Bound A M) (c : ℝ) : Bound (c • A) (c^2*M) := by
  intro x
  rw [smul_mulVec,energy_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h x) (sq_nonneg _)

theorem sqrt_increment (hs : 0 ≤ s) (ht : s ≤ t) :
    (√t-√s)^2 ≤ t-s := by
  have he := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ht) (Real.sqrt_nonneg s)
  nlinarith [Real.sq_sqrt hs,Real.sq_sqrt (hs.trans ht)]

theorem normalized_diff (ha : 0 < a) (hs : a ≤ s) (ht : s ≤ t) (hd : t-s ≤ d)
    (hm : 0 ≤ M) (hb : Bound ((√s)⁻¹ • B) M) (hi : Bound (A-B) (d*M)) :
    Bound ((√t)⁻¹ • A - (√s)⁻¹ • B) (4*d*M/a) := by
  have hs' := ha.trans_le hs
  have ht' := hs'.trans_le ht
  have he : (√t)⁻¹ • A - (√s)⁻¹ • B =
      (√t)⁻¹ • ((A-B) - (√t-√s) • ((√s)⁻¹ • B)) := by
    rw [sub_smul,smul_inv_smul₀ (Real.sqrt_pos_of_pos hs').ne',
      sub_sub_sub_cancel_right,smul_sub,inv_smul_smul₀ (Real.sqrt_pos_of_pos ht').ne']
  rw [he]
  apply ((hi.sub (hb.smul (√t-√s))).smul (√t)⁻¹).mono
  rw [inv_pow,Real.sq_sqrt ht'.le,inv_mul_eq_div]
  have hd' := (sub_nonneg.mpr ht).trans hd
  have hsq := (sqrt_increment hs'.le ht).trans hd
  calc
    _ ≤ 4*d*M/t := div_le_div_of_nonneg_right (by
      linarith [mul_le_mul_of_nonneg_right hsq hm]) ht'.le
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) ha (hs.trans ht)

def normalized (Y : ℝ → Ω → Matrix ι κ ℝ) (t : ℝ) (ω : Ω) := (√t)⁻¹ • Y t ω

def increment (Y : ℝ → Ω → Matrix ι κ ℝ) (a t : ℝ) (ω : Ω) := Y t ω-Y a ω

variable {Y : ℝ → Ω → Matrix ι κ ℝ}

structure BrownianInputs (μ : Measure Ω) (Y : ℝ → Ω → Matrix ι κ ℝ) : Prop where
  paths : ∀ᵐ ω ∂μ, ContinuousOn (fun t => Y t ω) (Set.Icc 0 1)
  symmetry : ∀ b ∈ Set.Icc (0 : ℝ) 1, SymmetricIncrements μ Y 0 b
  law : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 →
    IdentDistrib (increment Y a b) (fun ω => √(b-a) • normalized Y 1 ω) μ μ


omit [IsProbabilityMeasure μ] in
theorem BrownianInputs.shift (h : BrownianInputs μ Y)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    SymmetricIncrements μ (increment Y a) a b := by
  have h₀ := h.symmetry b ⟨ha.trans hab,hb⟩
  have hu : Set.Icc a b ⊆ Set.Icc (0 : ℝ) b :=
    Set.Icc_subset_Icc ha le_rfl
  let _ : SecondCountableTopology (Matrix ι κ ℝ) :=
    inferInstanceAs (SecondCountableTopology (ι → κ → ℝ))
  have hsub : Measurable (fun p : Matrix ι κ ℝ × Matrix ι κ ℝ => p.1-p.2) :=
    (continuous_fst.sub continuous_snd).measurable
  constructor
  · intro t ht
    exact hsub.comp ((h₀.meas t (hu ht)).prodMk (h₀.meas a ⟨ha,hab⟩))
  · intro t ht
    simpa only [increment,sub_sub_sub_cancel_right] using h₀.symmetric t (hu ht)
  · intro t ht s hs
    let u := insert a s
    have hmask : ∀ r ∈ u, r ∈ Set.Icc (0:ℝ) t := by
      intro r hr
      rcases Finset.mem_insert.mp hr with he|he
      · subst r
        exact ⟨ha,ht.1⟩
      exact ⟨ha.trans (hs r he).1,(hs r he).2⟩
    let f := fun (x : u → Matrix ι κ ℝ) (r : s) =>
      x ⟨r.val,Finset.mem_insert_of_mem r.property⟩ - x ⟨a,Finset.mem_insert_self a s⟩
    have hf : Measurable f := by
      apply Measurable.of_eval
      intro r
      have hi : ∀ i : u, Measurable (fun x : u → Matrix ι κ ℝ => x i) :=
        fun i => measurable_pi_apply i
      exact hsub.comp ((hi ⟨r.val,Finset.mem_insert_of_mem r.property⟩).prodMk
        (hi ⟨a,Finset.mem_insert_self a s⟩))
    have hi := (h₀.indep t (hu ht) u hmask).comp hf measurable_id
    simp only [increment,sub_sub_sub_cancel_right]
    exact hi

theorem BrownianInputs.maximal (h : BrownianInputs μ Y)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hm : 0 ≤ M) (hd : b-a ≤ d) :
    risk μ (fun ω => ∀ t ∈ Set.Icc a b, Bound (Y t ω-Y a ω) (d*M)) ≤
      2*risk μ (fun ω => Bound (normalized Y 1 ω) M) := by
  have hc : ∀ᵐ ω ∂μ, ContinuousOn (fun t => increment Y a t ω) (Set.Icc a b) := by
    filter_upwards [h.paths] with ω hω
    exact (hω.mono (Set.Icc_subset_Icc ha hb)).sub continuousOn_const
  apply ((h.shift ha hab hb).max_interval hab hc (d*M)).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  let F := {A : Matrix ι κ ℝ | ¬ Bound A (d*M)}
  have he := (h.law a b ha hab hb).measure_mem_eq
    (show MeasurableSet F from (bound_closed (d*M)).measurableSet.compl)
  change μ.real (increment Y a b ⁻¹' F) ≤ _
  rw [measureReal_def,he]
  apply risk_mono (P := fun ω => Bound (normalized Y 1 ω) M)
    (Q := fun ω => Bound (√(b-a) • normalized Y 1 ω) (d*M))
  intro ω hω
  apply (hω.smul _).mono
  rw [Real.sq_sqrt (sub_nonneg.mpr hab)]
  exact mul_le_mul_of_nonneg_right hd hm

end RegularCapacity.Spectral
end
