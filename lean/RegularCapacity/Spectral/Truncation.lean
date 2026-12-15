import RegularCapacity.Spectral.Whiten

/-!
# Spectral truncation at a positive level

Only the eigendirections below c are raised. We keep a quantitative
bound on the trace of the correction after returning to the original
coordinates. The bound is independent of the dimension.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Spectral

open Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable [DecidableEq ι] [DecidableEq κ]

namespace Spectrum

variable {F : Matrix κ κ ℝ} (s : Spectrum F) (c : ℝ)

def smallCount := (Finset.univ.filter (fun j => s.d j < c)).card

def raised := s.applyDiag (fun j => max c (s.d j))

def raisedInv := s.applyDiag (fun j => (max c (s.d j))⁻¹)

def shift := s.applyDiag (fun j => max c (s.d j) - s.d j)

theorem add_shift : F + s.shift c = s.raised c := by
  conv_lhs => lhs; rw [← s.apply_self]
  unfold shift raised
  rw [s.apply_add]
  congr 1
  ext j
  ring

theorem shift_factor : ∃ W : Matrix κ κ ℝ, s.shift c = Wᵀ*W :=
  s.apply_factor fun _ => sub_nonneg.mpr (le_max_right _ _)

theorem raised_factor (hc : 0 < c) : ∃ W : Matrix κ κ ℝ, s.raised c = Wᵀ*W :=
  s.apply_factor fun _ => hc.le.trans (le_max_left _ _)

theorem raised_inv (hc : 0 < c) : s.raised c * s.raisedInv c = 1 := by
  unfold raised raisedInv
  rw [s.apply_mul]
  have he : ∀ j, max c (s.d j) * (max c (s.d j))⁻¹ = 1 :=
    fun j => mul_inv_cancel₀ (hc.trans_le (le_max_left c (s.d j))).ne'
  simp only [he,s.apply_one]

theorem raisedInv_bound (hc : 0 < c) : Bound (s.raisedInv c) (1/c^2) := by
  apply s.apply_bound
  intro j
  rw [inv_pow,← one_div]
  exact one_div_le_one_div_of_le (sq_pos_of_pos hc)
    (pow_le_pow_left₀ hc.le (le_max_left _ _) 2)

theorem shift_trace {a : ℝ} (ha : ∀ j, -a ≤ s.d j) :
    (s.shift c).trace ≤ (s.smallCount c : ℝ) * (c+a) := by
  rw [shift,apply_trace]
  calc
    _ ≤ ∑ j, if s.d j < c then (c+a) else 0 := by
      apply Finset.sum_le_sum
      intro j _
      split
      · next h => rw [max_eq_left h.le]; linarith [ha j]
      · next h => rw [max_eq_right (le_of_not_gt h),sub_self]
    _ = _ := by rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]; rfl

end Spectrum

omit [DecidableEq κ] in
theorem sandwich_factor {A S : Matrix κ κ ℝ} (hs : Sᵀ = S)
    (h : ∃ W : Matrix κ κ ℝ, A = Wᵀ * W) :
    ∃ W : Matrix κ κ ℝ, S * A * S = Wᵀ * W := by
  obtain ⟨W,rfl⟩ := h
  exact ⟨W*S,by simp only [transpose_mul,hs,Matrix.mul_assoc]⟩

omit [DecidableEq κ] in
theorem sandwich_cost {A S : Matrix κ κ ℝ} (hs : Sᵀ = S)
    (h : ∃ W : Matrix κ κ ℝ, A = Wᵀ * W) {K : ℝ} (hk : 0 ≤ K) (hb : Bound S K) :
    (S * A * S).trace ≤ K * A.trace := by
  obtain ⟨W,rfl⟩ := h
  have he := hb.frob_right hk W
  simpa only [frobSq_trace,transpose_mul,hs,Matrix.mul_assoc] using he


variable {A : Matrix ι κ ℝ} {n η c M : ℝ} {B : κ → ℝ} {r : ι → ℝ}

def correction (s : Spectrum (whiten A n B r)) (c : ℝ) :=
  invRoot B * s.shift c * invRoot B

def clippedL (s : Spectrum (whiten A n B r)) (c : ℝ) :=
  rootMat B * s.raisedInv c * rootMat B

theorem correction_id (s : Spectrum (whiten A n B r)) (c : ℝ)
    (hb : ∀ j, 0 < B j) :
    coefficient A (diagonalCost n B r) (penalty ∘ r) + correction s c =
      invRoot B * s.raised c * invRoot B := by
  rw [← s.add_shift,Matrix.mul_add,Matrix.add_mul]
  have he : invRoot B * whiten A n B r * invRoot B =
      coefficient A (diagonalCost n B r) (penalty ∘ r) := by
    rw [whiten,← Matrix.mul_assoc,← Matrix.mul_assoc,(roots_cancel hb).2,
      Matrix.one_mul,Matrix.mul_assoc,(roots_cancel hb).1,Matrix.mul_one]
  rw [he]
  rfl

theorem clipped_inverse (s : Spectrum (whiten A n B r)) (hc : 0 < c)
    (hb : ∀ j, 0 < B j) :
    (coefficient A (diagonalCost n B r) (penalty ∘ r) + correction s c) *
      clippedL s c = 1 := by
  rw [correction_id s c hb,clippedL,← Matrix.mul_assoc,← Matrix.mul_assoc,
    Matrix.mul_assoc _ (invRoot B) (rootMat B),(roots_cancel hb).2,
    Matrix.mul_one,Matrix.mul_assoc _ (s.raised c),s.raised_inv c hc,
    Matrix.mul_one,(roots_cancel hb).2]

theorem clipped_symm (s : Spectrum (whiten A n B r)) (c : ℝ) :
    (clippedL s c)ᵀ = clippedL s c := by
  simp only [clippedL,Spectrum.raisedInv,transpose_mul,rootMat_T,
    Spectrum.apply_symm,Matrix.mul_assoc]

omit [DecidableEq ι] in
theorem Admissible.root_bound (h : Admissible n η B r) (hp : 0 < η) :
    Bound (rootMat B) (1/η^2) := by
  apply bound_diag
  intro j
  rw [Real.sq_sqrt (h.column_pos hp j).le]
  exact h.high j

omit [DecidableEq ι] in
theorem Admissible.inv_bound (h : Admissible n η B r) (hp : 0 < η) :
    Bound (invRoot B) (2/η) := by
  apply bound_diag
  intro j
  rw [inv_pow,Real.sq_sqrt (h.column_pos hp j).le,← one_div,
    div_le_div_iff₀ (h.column_pos hp j) hp]
  linarith [h.low j]

omit [DecidableEq κ] in
theorem Admissible.penalty_bound (h : Admissible n η B r) (hp : 0 < η) :
    Bound (diagonal (penalty ∘ r)) (1/η^2) := by
  apply bound_diag
  intro i
  obtain ⟨⟨hn,hu⟩,_⟩ := penalty_facts hp (h.rows i)
  simpa only [div_pow,one_pow,Function.comp_apply] using pow_le_pow_left₀ hn hu 2

def mapBudget (η c M : ℝ) :=
  (1/η^2 * M) * (1/η^2 * (1/c^2) * (1/η^2))

theorem clipped_map_bound (s : Spectrum (whiten A n B r)) (hc : 0 < c)
    (h : Admissible n η B r) (hp : 0 < η) (ha : Bound A M) (hm : 0 ≤ M) :
    Bound (rowMap A (penalty ∘ r) (clippedL s c)) (mapBudget η c M) := by
  have hb := h.root_bound hp
  exact ((h.penalty_bound hp).mul ha (by positivity)).mul
    ((hb.mul (s.raisedInv_bound c hc) (by positivity)).mul hb (by positivity))
    (by positivity)


def raiseBudget (η c M : ℝ) (k : ℕ) := 2/η * (k * (c+M*(1/η^2)))

theorem correction_trace (s : Spectrum (whiten A n B r)) (hc : 0 < c)
    (h : Admissible n η B r) (hn : 0 < n) (hp : 0 < η)
    (hm : (Fintype.card ι : ℝ)/n ≤ M) {k : ℕ} (hk : s.smallCount c ≤ k) :
    (correction s c).trace ≤ raiseBudget η c M k := by
  have h0 := (h.row_mean hn hp hm).1.trans (h.row_mean hn hp hm).2
  have hcast : (s.smallCount c : ℝ) ≤ k := by exact_mod_cast hk
  have he := (s.shift_trace c (whitening_lower s h hn hp hm)).trans
    (mul_le_mul_of_nonneg_right hcast (by positivity))
  exact (sandwich_cost (invRoot_T B) (s.shift_factor c) (by positivity) (h.inv_bound hp)).trans
    (mul_le_mul_of_nonneg_left he (by positivity))

end RegularCapacity.Spectral
end
