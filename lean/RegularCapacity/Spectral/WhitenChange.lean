import RegularCapacity.Spectral.Lift
import RegularCapacity.Spectral.WeightChange

/-!
# Stability of the whitened coefficient

We distinguish two perturbations. Moving the matrix at fixed weights
costs a Frobenius error. Moving the weights at a fixed matrix costs an
operator error independent of the dimension.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Spectral

open Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable [DecidableEq ι] [DecidableEq κ]

variable {A A' : Matrix ι κ ℝ} {B B' : κ → ℝ} {r r' : ι → ℝ} {η n M δ R : ℝ}

def matrixModulus (η M : ℝ) :=
  let K := 1/η^2
  productConstant (M*K*K) (M*K) (K*K) K

theorem matrixModulus_nonneg (η : ℝ) (hm : 0 ≤ M) : 0 ≤ matrixModulus η M := by
  simp only [matrixModulus,productConstant]
  positivity

theorem whiten_matrix (h : Admissible n η B r) (hp : 0 < η)
    (ha : Bound A M) (ha' : Bound A' M) (hm : 0 ≤ M)
    (hr : frobSq (A-A') ≤ R) :
    FrobDiff (whiten A n B r) (whiten A' n B r) R (matrixModulus η M) := by
  have hd := h.penalty_bound hp
  have hb := h.root_bound hp
  have hu := ha.mul hb hm
  have hv := ha'.mul hb hm
  have he : FrobDiff (A*rootMat B) (A'*rootMat B) R (1/η^2) := by
    rw [FrobDiff,← Matrix.sub_mul]
    exact (hb.frob_right (by positivity) _).trans (mul_le_mul_of_nonneg_left hr (by positivity))
  have ht := (he.transpose.right hd (by positivity)).mul he
    ((hu.transpose (by positivity)).mul hd (by positivity)) hv (by positivity) (by positivity)
  rw [FrobDiff,whiten_eq _ _ _ (h.column_pos hp),whiten_eq _ _ _ (h.column_pos hp),
    add_sub_add_left_eq_sub]
  exact ht

omit [DecidableEq ι] in
theorem center_diff (h : Admissible n η B r) (h' : Admissible n η B' r') (hp : 0 < η)
    (hn : 0 < n) (hd : 0 ≤ δ) (hm : (Fintype.card ι : ℝ)/n ≤ M)
    (hb : Near B B' δ) (hr : Near r r' δ) :
    OpDiff (diagonal (fun j => avg n r * B j))
      (diagonal (fun j => avg n r' * B' j)) δ ((M+M*(1/η^2))^2) := by
  apply OpDiff.diag
  intro j
  have h₁ := h.row_mean hn hp hm
  have hm' := h₁.1.trans h₁.2
  rw [show avg n r * B j-avg n r' * B' j =
    avg n r*(B j-B' j)+(avg n r-avg n r')*B' j by ring,add_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg h₁.1,abs_of_pos (h'.column_pos hp j),
    mul_right_comm M (1/η^2)]
  exact add_le_add (mul_le_mul h₁.2 (hb j) (abs_nonneg _) hm')
    (mul_le_mul (hr.average hn hd hm) (h'.high j)
      (h'.column_pos hp j).le (mul_nonneg hm' hd))

def weightModulus (η M : ℝ) :=
  let K := 1/η^2
  let D := M*(1/√(η/2))^2
  let U := productConstant (M*K) K D (K^2)
  2*(M+M*K)^2 + 2*productConstant (M*K*K) (M*K) U D


theorem weightModulus_nonneg (η : ℝ) (hm : 0 ≤ M) : 0 ≤ weightModulus η M := by
  simp only [weightModulus,productConstant]
  positivity

theorem whiten_weights (h : Admissible n η B r) (h' : Admissible n η B' r')
    (hp : 0 < η) (hn : 0 < n) (hd : 0 ≤ δ) (hm : (Fintype.card ι : ℝ)/n ≤ M)
    (hb : Near B B' δ) (hr : Near r r' δ) (ha : Bound A M) :
    OpDiff (whiten A n B r) (whiten A n B' r') δ (weightModulus η M) := by
  have hm' : 0 ≤ M := (by positivity : 0 ≤ (Fintype.card ι : ℝ)/n).trans hm
  have he := ((root_diff h h' hp hb).left ha hm')
  have hu := ha.mul (h.root_bound hp) hm'
  have hv := ha.mul (h'.root_bound hp) hm'
  have hx := hu.transpose (by positivity)
  have hw := (he.transpose (by positivity)).mul (penalty_diff h h' hp hr)
    hx (h'.penalty_bound hp) (by positivity) (by positivity)
  have hy := hw.mul he (hx.mul (h.penalty_bound hp) (by positivity)) hv (by positivity)
    (by unfold productConstant; positivity)
  have hc := (center_diff h h' hp hn hd hm hb hr).symm
  rw [whiten_eq _ _ _ (h.column_pos hp),whiten_eq _ _ _ (h'.column_pos hp)]
  refine OpDiff.add (K := (M+M*(1/η^2))^2) ?_ hy
  rw [OpDiff,sub_sub_sub_cancel_left]
  exact hc

def totalModulus (η M : ℝ) := 2*(1*weightModulus η M) + 2*matrixModulus η M

theorem totalModulus_nonneg (η : ℝ) (hm : 0 ≤ M) : 0 ≤ totalModulus η M := by
  have h₁ := weightModulus_nonneg η hm
  have h₂ := matrixModulus_nonneg η hm
  unfold totalModulus
  positivity

theorem whiten_both (h : Admissible n η B r) (h' : Admissible n η B' r')
    (hp : 0 < η) (hn : 0 < n) (hd : 0 ≤ δ) (hcard : (Fintype.card κ : ℝ) = n)
    (hm : (Fintype.card ι : ℝ)/n ≤ M) (hb : Near B B' δ) (hr : Near r r' δ)
    (ha : Bound A M) (ha' : Bound A' M) (hR : frobSq (A-A') ≤ R) :
    FrobDiff (whiten A n B r) (whiten A' n B' r') (n*δ^2+R) (totalModulus η M) := by
  have hm' : 0 ≤ M := (by positivity : 0 ≤ (Fintype.card ι : ℝ)/n).trans hm
  have h₁ := weightModulus_nonneg η hm'
  have h₂ := matrixModulus_nonneg η hm'
  have hv := (whiten_weights h h' hp hn hd hm hb hr ha).frob h₁
    (by rw [hcard,one_mul] : (Fintype.card κ : ℝ) ≤ 1*n)
  have hw := whiten_matrix h' hp ha ha' hm' hR
  exact (hv.enlarge (by positivity) (le_add_of_nonneg_right ((frobSq_nonneg _).trans hR))).chain
    (hw.enlarge h₂ (le_add_of_nonneg_left (by positivity)))

end RegularCapacity.Spectral
end
