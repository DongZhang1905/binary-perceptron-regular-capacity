import RegularCapacity.Spectral.Column
import RegularCapacity.Spectral.Whiten

/-!
# From deleted quadratic forms to both trace equations

The hypothesis on deleted quadratic forms only involves matrices built
from the retained observations. The separate full-matrix assumptions
enter after the deletion estimates, through the rank-one trace bound.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Spectral

open Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable [DecidableEq ι] [DecidableEq κ]

def linCoeff (A : Matrix ι κ ℝ) (n : ℝ) (B : κ → ℝ) (r : ι → ℝ) :=
  coefficient A (diagonalCost n B r) (penalty ∘ r)

def invCol (A : Matrix ι κ ℝ) (n : ℝ) (B : κ → ℝ) (r : ι → ℝ) :=
  (linCoeff A n B r)⁻¹

def invRow (A : Matrix ι κ ℝ) (n : ℝ) (B : κ → ℝ) (r : ι → ℝ) :=
  rowResolvent A (penalty ∘ r) (invCol A n B r)

def minorInv (A : Matrix ι κ ℝ) (n : ℝ) (B : κ → ℝ) (r : ι → ℝ) (j : κ) :=
  keep j * (padded (linCoeff A n B r) j)⁻¹ * keep j

def dropCol (A : Matrix ι κ ℝ) (n : ℝ) (B : κ → ℝ) (r : ι → ℝ) (j : κ) :=
  rowResolvent A (penalty ∘ r) (minorInv A n B r j)

theorem dropCol_erase (A : Matrix ι κ ℝ) (n : ℝ) (B : κ → ℝ) (r : ι → ℝ) (j : κ) :
    dropCol (A*keep j) n B r j = dropCol A n B r j := by
  unfold dropCol minorInv linCoeff
  rw [padded_erase]
  unfold rowResolvent rowMap
  rw [transpose_mul,keep_T]
  simp only [← Matrix.mul_assoc,Matrix.mul_assoc _ (keep j) (keep j),keep_idem]

def tilt (r : ι → ℝ) (t : ℝ) (i : ι) := t*r i

structure DeletedForms (A : Matrix ι κ ℝ) (n ε : ℝ) (B : κ → ℝ) (r : ι → ℝ) : Prop where
  rows : ∀ i, let Y := invCol (keep i*A) n B r
    |(A*Y*Aᵀ) i i - Y.trace/n| ≤ ε
  columns : ∀ j, let T := dropCol A n B r j
    |(Aᵀ*T*A) j j - T.trace/n| ≤ ε

structure InverseBounds (A : Matrix ι κ ℝ) (n K : ℝ) (B : κ → ℝ) (r : ι → ℝ) : Prop where
  full : linCoeff A n B r * invCol A n B r = 1
  row : ∀ i, linCoeff (keep i*A) n B r * invCol (keep i*A) n B r = 1
  col : ∀ j, Principal (linCoeff A n B r) j (minorInv A n B r j)
  left : Bound (invCol A n B r) K
  right : Bound (invRow A n B r) K
  leftDel : ∀ i, Bound (invCol (keep i*A) n B r) K
  rightDel : ∀ j, Bound (dropCol A n B r j) K


variable {A : Matrix ι κ ℝ} {n η K ε t : ℝ} {B : κ → ℝ} {r : ι → ℝ}

omit [DecidableEq ι] in
theorem trace_transfer {X Y : Matrix ι ι ℝ} {q a : ℝ}
    (hn : 0 < n) (hk : 0 ≤ K) (hx : Bound X K) (hy : Bound Y K)
    (ho : Outer (Y-X)) (hq : |q - Y.trace/n| ≤ ε) :
    |(q-a) - (X.trace/n-a)| ≤ ε + 2*√K/n := by
  have he := ho.trace_sub hy hx hk
  rw [sub_sub_sub_cancel_right,← sub_add_sub_cancel q (Y.trace/n) (X.trace/n)]
  apply (abs_add_le _ _).trans
  apply add_le_add hq
  rw [← sub_div,abs_div,abs_of_pos hn]
  exact div_le_div_of_nonneg_right he hn.le

omit [DecidableEq ι] [DecidableEq κ] in
theorem Admissible.tilt_le (h : Admissible n η B r) (hp : 0 < η)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (i : ι) : t*r i < 1 := by
  have hle := mul_le_of_le_one_left (h.rows i).1 ht.2
  linarith [(h.rows i).2]

theorem DeletedForms.equations (hn : 0 < n) (hk : 0 ≤ K) (hp : 0 < η)
    (had : Admissible n η B r) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hi : InverseBounds A n K B (tilt r t)) (hf : DeletedForms A n ε B (tilt r t)) :
    TraceEquations n (ε+2*√K/n) B r t
      ((invCol A n B (tilt r t)).trace/n) ((invRow A n B (tilt r t)).trace/n) := by
  let u := tilt r t
  refine ⟨fun i => (A*invCol (keep i*A) n B u*Aᵀ) i i - 1,
    fun j => (Aᵀ*dropCol A n B u j*A) j j - t*avg n r,?_,?_,?_,?_⟩
  · intro i
    exact trace_transfer hn hk hi.left (hi.leftDel i)
      (outer_row i hi.full (hi.row i)) (hf.rows i)
  · intro j
    exact trace_transfer hn hk hi.right (hi.rightDel j)
      (outer_col (hi.col j) hi.full A (penalty ∘ u)) (hf.columns j)
  · apply avg_congr (f := fun i => invRow A n B u i i)
    intro i
    exact row_response i hi.full (hi.row i) (had.tilt_le hp ht i) rfl
  · apply avg_congr (f := fun j => invCol A n B u j j)
    intro j
    apply col_response (hi.col j) hi.full (had.column_pos hp j)
    exact congrArg (fun y => 1/B j - y) (avg_mul n t r)

end RegularCapacity.Spectral
end
