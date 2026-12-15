import RegularCapacity.Spectral.Operator
import RegularCapacity.Spectral.Resolvents

/-!
# The whitened matrix and its lower spectral bound

The lower spectral bound holds on the whole admissible set. It controls
the size of a correction on the few exceptional eigenvectors separately
from the estimate on their number.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Spectral

open Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

variable [DecidableEq ι] [DecidableEq κ]

def rootMat (B : κ → ℝ) := diagonal (fun j => √(B j))

def invRoot (B : κ → ℝ) := diagonal (fun j => (√(B j))⁻¹)

omit [Fintype κ] in
theorem rootMat_T (B : κ → ℝ) : (rootMat B)ᵀ = rootMat B := diagonal_transpose _

omit [Fintype κ] in
theorem invRoot_T (B : κ → ℝ) : (invRoot B)ᵀ = invRoot B := diagonal_transpose _

theorem roots_cancel {B : κ → ℝ} (hb : ∀ j, 0 < B j) :
    rootMat B * invRoot B = 1 ∧ invRoot B * rootMat B = 1 := by
  simp only [rootMat,invRoot,diagonal_mul_diagonal,
    mul_inv_cancel₀ (Real.sqrt_pos_of_pos (hb _)).ne',
    inv_mul_cancel₀ (Real.sqrt_pos_of_pos (hb _)).ne',diagonal_one,and_self]

def whiten (A : Matrix ι κ ℝ) (n : ℝ) (B : κ → ℝ) (r : ι → ℝ) :=
  rootMat B * coefficient A (diagonalCost n B r) (penalty ∘ r) * rootMat B

theorem whiten_eq (A : Matrix ι κ ℝ) (n : ℝ) {B : κ → ℝ} (r : ι → ℝ)
    (hb : ∀ j, 0 < B j) :
    whiten A n B r = 1 - diagonal (fun j => avg n r * B j) +
      (A * rootMat B)ᵀ * diagonal (penalty ∘ r) * (A * rootMat B) := by
  have hd : rootMat B * diagonal (diagonalCost n B r) * rootMat B =
      1 - diagonal (fun j => avg n r * B j) := by
    rw [rootMat,diagonal_mul_diagonal,diagonal_mul_diagonal,
      ← diagonal_one (n := κ) (α := ℝ),diagonal_sub]
    congr 1
    funext j
    rw [diagonalCost,mul_right_comm,Real.mul_self_sqrt (hb j).le,mul_sub,
        mul_one_div,div_self (hb j).ne',mul_comm]
  rw [whiten,coefficient,Matrix.mul_add,Matrix.add_mul,hd,transpose_mul,rootMat_T]
  simp only [Matrix.mul_assoc]

theorem whiten_symm (A : Matrix ι κ ℝ) (n : ℝ) (B : κ → ℝ) (r : ι → ℝ) :
    (whiten A n B r)ᵀ = whiten A n B r := by
  simp only [whiten,coefficient,transpose_mul,transpose_transpose,rootMat_T,
    transpose_add,diagonal_transpose,Matrix.mul_assoc]

omit [Fintype κ] [DecidableEq κ] in
theorem diagonal_quadratic (A : Matrix ι κ ℝ) (d : ι → ℝ) (j : κ) :
    (Aᵀ * diagonal d * A) j j = ∑ i, d i * A i j ^ 2 := by
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_diagonal,transpose_apply]
  ring

theorem Spectrum.coordinates {F : Matrix κ κ ℝ} (s : Spectrum F) :
    s.Uᵀ * F * s.U = diagonal s.d := by
  conv_lhs => lhs; rhs; rw [s.repr]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,s.left,Matrix.one_mul,
    Matrix.mul_assoc,s.left,Matrix.mul_one]


variable {B : κ → ℝ} {r : ι → ℝ} {n η M : ℝ}

omit [DecidableEq ι] [DecidableEq κ] in
theorem Admissible.column_pos (h : Admissible n η B r) (hp : 0 < η) (j : κ) :
    0 < B j := (half_pos hp).trans_le (h.low j)

omit [DecidableEq ι] [DecidableEq κ] in
theorem Admissible.row_mean (h : Admissible n η B r) (hn : 0 < n) (hp : 0 < η)
    (hm : (Fintype.card ι : ℝ)/n ≤ M) : 0 ≤ avg n r ∧ avg n r ≤ M := by
  refine ⟨avg_nonneg hn.le fun i => (h.rows i).1,?_⟩
  have he := avg_mono hn.le (fun i => show r i ≤ 1 by linarith [(h.rows i).2])
  rw [avg_const,mul_one] at he
  exact he.trans hm

theorem whitening_lower {A : Matrix ι κ ℝ} (s : Spectrum (whiten A n B r))
    (h : Admissible n η B r) (hn : 0 < n) (hp : 0 < η)
    (hm : (Fintype.card ι : ℝ)/n ≤ M) (j : κ) :
    -(M * (1/η^2)) ≤ s.d j := by
  have he := s.coordinates
  conv_lhs at he => lhs; rhs; rw [whiten_eq A n r (h.column_pos hp)]
  rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub,Matrix.sub_mul,
    Matrix.mul_one,s.left] at he
  have he' := congrArg (fun Z : Matrix κ κ ℝ => Z j j) he
  have regroup : s.Uᵀ * ((A * rootMat B)ᵀ * diagonal (penalty ∘ r) * (A * rootMat B)) * s.U =
      (A * rootMat B * s.U)ᵀ * diagonal (penalty ∘ r) * (A * rootMat B * s.U) := by
    simp only [transpose_mul,Matrix.mul_assoc]
  simp only [regroup,Matrix.add_apply,Matrix.sub_apply,Matrix.one_apply_eq,
    diagonal_quadratic,diagonal_apply_eq] at he'
  have hnneg : 0 ≤ ∑ i, (penalty ∘ r) i * (A * rootMat B * s.U) i j ^ 2 :=
    Finset.sum_nonneg fun i _ =>
      mul_nonneg (penalty_facts hp (h.rows i)).1.1 (sq_nonneg _)
  have hu : ∑ i, s.U i j ^ 2 = 1 := by
    have eq := congrArg (fun Z : Matrix κ κ ℝ => Z j j) s.left
    simpa only [Matrix.mul_apply,transpose_apply,Matrix.one_apply_eq,sq] using eq
  have hm0 : 0 ≤ M := (h.row_mean hn hp hm).1.trans (h.row_mean hn hp hm).2
  have hle : (∑ i, avg n r * B i * s.U i j ^ 2) ≤ M * (1/η^2) := by
    calc
      _ ≤ ∑ i, M * (1/η^2) * s.U i j ^ 2 := by
        apply Finset.sum_le_sum
        exact fun i _ => mul_le_mul_of_nonneg_right
          (mul_le_mul (h.row_mean hn hp hm).2 (h.high i) (h.column_pos hp i).le hm0)
          (sq_nonneg _)
      _ = _ := by rw [← Finset.mul_sum,hu,mul_one]
  linarith

end RegularCapacity.Spectral
end
