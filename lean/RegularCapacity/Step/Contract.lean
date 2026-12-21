import RegularCapacity.Step.Cross

/-!
# Summing over columns at matrix normalization
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Step

open MeasureTheory Filter Topology Set
variable {Ω ι κ : Type*} [Fintype κ] [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}
open scoped Real

def contract (f : κ → Ω → ℝ) := (√(Fintype.card κ : ℝ))⁻¹ • (∑ j, f j)

omit [MeasurableSpace Ω] in
theorem contract_apply (f : κ → Ω → ℝ) (w : Ω) :
    contract f w = (√(Fintype.card κ : ℝ))⁻¹ * ∑ j, f j w := by
  simp [contract, Finset.sum_apply]

omit [MeasurableSpace Ω] in
theorem contract_sub (f g : κ → Ω → ℝ) :
    contract f - contract g = contract (fun j => f j - g j) := by
  rw [contract,contract,← smul_sub,← Finset.sum_sub_distrib,contract]

omit [MeasurableSpace Ω] in
theorem contract_sum {α : Type*} (s : Finset α) (f : α → κ → Ω → ℝ) :
    ∑ i ∈ s, contract (f i) = contract (fun j => ∑ i ∈ s, f i j) := by
  simp only [contract,← Finset.smul_sum]
  rw [Finset.sum_comm]

omit [MeasurableSpace Ω] in
theorem contract_pulse (A : κ → ι → Ω → ℝ) (W : ι → Ω → ℝ) :
    pulse (fun i => contract (fun j => A j i)) W = contract (fun j => pulse (A j) W) := by
  simp only [contract,pulse,Finset.sum_mul,smul_mul_assoc,← Finset.smul_sum]
  rw [Finset.sum_comm]

theorem contract_l2 {f : κ → Ω → ℝ} (hi : ∀ i, MemLp (f i) 2 μ) :
    MemLp (contract f) 2 μ :=
  (memLp_finsetSum' _ (fun i _ => hi i)).const_smul _

omit [MeasurableSpace Ω] in
theorem contract_sq (f : κ → Ω → ℝ) (w : Ω) : (contract f w)^2 ≤ ∑ i, f i w ^ 2 := by
  rw [contract_apply,mul_pow,inv_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : κ => (1:ℝ)) (fun i => f i w)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at h
  have hk : 0 ≤ (Fintype.card κ : ℝ) := Nat.cast_nonneg _
  rcases hk.eq_or_lt with h₀|h₀
  · rw [← h₀,inv_zero,zero_mul]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact (inv_mul_le_iff₀ h₀).mpr h

theorem contract_second {f : κ → Ω → ℝ} (hi : ∀ i, MemLp (f i) 2 μ) :
    second μ (contract f) ≤ ∑ i, second μ (f i) := by
  have hh (i) (_ : i ∈ Finset.univ) := (hi i).integrable_sq
  unfold second
  rw [← integral_finsetSum _ hh]
  exact integral_mono (contract_l2 hi).integrable_sq (integrable_finsetSum _ hh) (contract_sq f)

end RegularCapacity.Step
end

/-!
# Conditional centering is preserved by convergence in mean square
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Step

open MeasureTheory Filter Topology Set
open ProbabilityTheory
variable {Ω : Type*} {m l : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X Y Z : Ω → ℝ}

theorem cond_bound (hm : m ≤ m₀) (hx : MemLp X 2 μ)
    (hy : MemLp Y 2 μ) (he : μ[X | m] =ᵐ[μ] Y) (ht : StronglyMeasurable[m] Y) :
    second μ Y ≤ second μ X := by
  have hh := transfer hm ht (hx.integrable one_le_two) (hy.integrable_mul hx) he
  have h : 0 ≤ second μ (X-Y) := second_nonneg _
  rw [minus hx hy,swap X Y,hh,self] at h
  linarith

theorem closed (hm : m ≤ m₀) (hx : MemLp X 2 μ) {f : ℕ → Ω → ℝ}
    (hi : ∀ k, MemLp (f k) 2 μ) (hc : ∀ k, μ[f k | m] =ᵐ[μ] 0)
    (hl : Tendsto (fun k => second μ (X-f k)) atTop (𝓝 0)) :
    μ[X | m] =ᵐ[μ] 0 := by
  have hy : MemLp μ[X | m] 2 μ := hx.condExp one_le_two
  have hb (k : ℕ) : second μ μ[X | m] ≤ second μ (X-f k) := by
    refine cond_bound hm (hx.sub (hi k)) hy ?_ stronglyMeasurable_condExp
    refine (condExp_sub (hx.integrable one_le_two) ((hi k).integrable one_le_two) m).trans ?_
    filter_upwards [hc k] with w hw
    simp [hw]
  have hh := le_antisymm (ge_of_tendsto hl (Eventually.of_forall hb)) (second_nonneg _)
  have hsq := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hy.integrable_sq).mp hh
  filter_upwards [hsq] with w hw
  exact sq_eq_zero_iff.mp hw

theorem earlier (h : l ≤ m) (hm : m ≤ m₀) (he : μ[X | m] =ᵐ[μ] 0) :
    μ[X | l] =ᵐ[μ] 0 := by
  refine (condExp_condExp_of_le h hm).symm.trans ((condExp_congr_ae he).trans ?_)
  simp

omit [IsProbabilityMeasure μ] in
theorem sums_zero {ι : Type*} {s : Finset ι} {A : ι → Ω → ℝ}
    (hi : ∀ i ∈ s, Integrable (A i) μ) (he : ∀ i ∈ s, μ[A i | m] =ᵐ[μ] 0) :
    μ[∑ i ∈ s, A i | m] =ᵐ[μ] 0 := by
  refine (condExp_finsetSum hi m).trans ?_
  filter_upwards [(ae_ball_iff s.countable_toSet).2 he] with w hw
  simp only [Finset.sum_apply]
  exact Finset.sum_eq_zero fun i h => hw i h

end RegularCapacity.Step
end
