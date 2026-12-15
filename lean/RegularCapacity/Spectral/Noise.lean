import RegularCapacity.Spectral.Hilbert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The two linear terms in the joint bound

The frame vectors are the coordinate noise directions divided by √n.
Over an interval of length P they have squared norm p = P/n.
The three Gram identities below also cover an interval of length zero.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Spectral

open Matrix
open scoped InnerProductSpace

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def energy (x : ι → ℝ) := ∑ i, x i ^ 2

theorem energy_nonneg (x : ι → ℝ) : 0 ≤ energy x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

def drift (e : ι → κ → E) (v : κ → E) (i : ι) := ∑ j, ⟪v j,e i j⟫_ℝ

def noise (e : ι → κ → E) (x : κ → ℝ) (i : ι) := ∑ j, x j • e i j

def linear (e : ι → κ → E) (l : ι → ℝ) (j : κ) := ∑ i, l i • e i j

theorem drift_pair (e : ι → κ → E) (v : κ → E) (l : ι → ℝ) :
    pair v (linear e l) = ∑ i, l i * drift e v i := by
  simp only [pair,linear,inner_sum,real_inner_smul_right,drift,Finset.mul_sum]
  exact Finset.sum_comm

variable [DecidableEq ι] [DecidableEq κ] {e : ι → κ → E} {p : ℝ}

def Frame (e : ι → κ → E) (p : ℝ) : Prop :=
  ∀ i j i' j', ⟪e i j,e i' j'⟫_ℝ = if i = i' then (if j = j' then p else 0) else 0

omit [Fintype ι] in
theorem Frame.noise_gram (h : Frame e p) (x : κ → ℝ) (i i' : ι) :
    ⟪noise e x i,noise e x i'⟫_ℝ = if i = i' then p * energy x else 0 := by
  unfold Frame at h
  unfold noise
  rw [sum_inner]
  by_cases hi : i = i'
  · subst i'
    simp only [inner_sum,real_inner_smul_left,real_inner_smul_right,h,
      ite_true,mul_ite,mul_zero,Fintype.sum_ite_eq,energy,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · simp [inner_sum,real_inner_smul_left,real_inner_smul_right,h,hi]

omit [Fintype κ] in
theorem Frame.linear_gram (h : Frame e p) (l : ι → ℝ) (j j' : κ) :
    ⟪linear e l j,linear e l j'⟫_ℝ = if j = j' then p * energy l else 0 := by
  unfold Frame at h
  unfold linear
  rw [sum_inner]
  by_cases hj : j = j'
  · subst j'
    simp only [inner_sum,real_inner_smul_left,real_inner_smul_right,h,
      ite_true,mul_ite,mul_zero,Fintype.sum_ite_eq,energy,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · simp [inner_sum,real_inner_smul_left,real_inner_smul_right,h,hj]

theorem Frame.cross_gram (h : Frame e p) (x : κ → ℝ) (l : ι → ℝ) (i : ι) (j : κ) :
    ⟪noise e x i,linear e l j⟫_ℝ = p * l i * x j := by
  unfold Frame at h
  unfold noise linear
  rw [sum_inner]
  simp only [inner_sum,real_inner_smul_left,real_inner_smul_right,h,
    mul_ite,mul_zero,Fintype.sum_ite_eq,Fintype.sum_ite_eq']
  ring


theorem Frame.cross (h : Frame e p) (A : Matrix ι κ ℝ) (x : κ → ℝ) (l : ι → ℝ) :
    pair (noise e x) (act A (linear e l)) = p * ∑ i, l i * (A *ᵥ x) i := by
  simp only [pair,act,inner_sum,real_inner_smul_right,h.cross_gram,
    Matrix.mulVec,dotProduct,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The bound uses P‖l‖²/n, which stays bounded even for short intervals. -/
theorem Frame.cross_bound (h : Frame e p) (hp : 0 ≤ p) (A : Matrix ι κ ℝ)
    (x : κ → ℝ) (l : ι → ℝ) {K : ℝ} (ha : energy (A *ᵥ x) ≤ K * energy x) :
    -(p * energy l + K * (p * energy x)) ≤ 2 * pair (noise e x) (act A (linear e l)) := by
  rw [h.cross]
  have hb : -(energy l + energy (A *ᵥ x)) ≤ 2 * ∑ i, l i * (A *ᵥ x) i := by
    unfold energy
    rw [← Finset.sum_add_distrib,← Finset.sum_neg_distrib,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (l i + (A *ᵥ x) i)]
  linarith [mul_le_mul_of_nonneg_left hb hp,mul_le_mul_of_nonneg_left ha hp]

def slopeVector (P : ℝ) (b : ι → ℝ) (i : ι) := b i / P

omit [DecidableEq ι] in
theorem slope_energy (P : ℝ) (b : ι → ℝ) :
    P * energy (slopeVector P b) = energy b / P := by
  by_cases h : P = 0
  · simp [h]
  simp only [slopeVector,energy,div_pow,← Finset.sum_div]
  field_simp

omit [DecidableEq ι] [DecidableEq κ] in
theorem slope_pair (P : ℝ) (e : ι → κ → E) (v : κ → E) :
    pair v (linear e (slopeVector P (drift e v))) = energy (drift e v) / P := by
  rw [drift_pair,energy,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  simp only [slopeVector,div_mul_eq_mul_div,sq]

theorem Frame.drift_energy (h : Frame e p) {n : ℝ} (hn : (Fintype.card κ : ℝ) = n)
    (v : κ → E) : energy (drift e v) / (n*p) ≤ pair v v := by
  let l := slopeVector (n*p) (drift e v)
  have hu : pair (linear e l) (linear e l) = energy (drift e v) / (n*p) := by
    have he := quadratic_orthogonal (1 : Matrix κ κ ℝ) (h.linear_gram l)
    rw [act_one,Matrix.trace_one,hn] at he
    rw [he,← slope_energy]
    unfold l
    ring
  have hh := pair_nonneg (v - linear e l)
  rw [pair_sub_left,pair_sub_right,pair_sub_right,hu,pair_comm (linear e l)] at hh
  have hx : pair v (linear e l) = energy (drift e v)/(n*p) := slope_pair _ _ _
  linarith

end RegularCapacity.Spectral
end
