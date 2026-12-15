import RegularCapacity.Spectral.Row

/-!
# The column Schur complement

Deleting a column means restricting the coefficient to a principal
submatrix. Padding the missing coordinate with a one makes it possible
to invert on the original index type. Projecting the inverse removes
the extra coordinate before evaluating the quadratic form.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Spectral

open Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable [DecidableEq ι] [DecidableEq κ]

variable {K L Y Z : Matrix κ κ ℝ} {j : κ}

def padded (K : Matrix κ κ ℝ) (j : κ) := keep j * K * keep j + pivot j

structure Principal (K : Matrix κ κ ℝ) (j : κ) (Y : Matrix κ κ ℝ) : Prop where
  left : keep j * Y = Y
  right : Y * keep j = Y
  inverse : keep j * K * Y = keep j

theorem principal_of_padded (hz : padded K j * Z = 1) :
    Principal K j (keep j * Z * keep j) := by
  refine ⟨?_,?_,?_⟩
  · rw [← Matrix.mul_assoc,← Matrix.mul_assoc,keep_idem]
  · rw [Matrix.mul_assoc _ (keep j) _,keep_idem]
  · have he : keep j * padded K j = keep j*K*keep j := by
      rw [padded,mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc,keep_idem,
        keep_pivot,add_zero]
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← he,Matrix.mul_assoc (keep j) (padded K j),
      hz,mul_one,keep_idem]

theorem Principal.pivot_left (h : Principal K j Y) : pivot j * Y = 0 := by
  rw [← h.left,← Matrix.mul_assoc,pivot_keep,zero_mul]

theorem Principal.pivot_right (h : Principal K j Y) : Y * pivot j = 0 := by
  rw [← h.right,Matrix.mul_assoc,keep_pivot,mul_zero]

theorem Principal.update (h : Principal K j Y) (hl : K*L = 1) :
    L-Y = L*pivot j*(1-K*Y) := by
  have he : keep j * (1-K*Y) = 0 := by
    rw [mul_sub,mul_one,← Matrix.mul_assoc,h.inverse,sub_self]
  rw [keep,sub_mul,one_mul,sub_eq_zero] at he
  rw [Matrix.mul_assoc,← he,mul_sub,mul_one,← Matrix.mul_assoc,mul_eq_one_comm.mp hl,one_mul]

theorem Principal.schur (h : Principal K j Y) (hl : K*L = 1) :
    L j j * (K-K*Y*K) j j = 1 := by
  have he : L*pivot j*(K-K*Y*K) = (L-Y)*K := by
    rw [h.update hl,Matrix.mul_assoc _ (1-K*Y) K,sub_mul,one_mul]
  have hy := congrArg (fun A : Matrix κ κ ℝ => A j j)
    (show pivot j * (Y*K) = 0 by rw [← Matrix.mul_assoc,h.pivot_left,zero_mul])
  simp only [pivot_mul,ite_true,Matrix.zero_apply] at hy
  rw [← mul_pivot_mul,he,sub_mul,mul_eq_one_comm.mp hl,Matrix.sub_apply,hy,
    sub_zero,Matrix.one_apply_eq]


variable {A : Matrix ι κ ℝ} {c : κ → ℝ} {d : ι → ℝ}

theorem col_diagonal (h : Principal (coefficient A c d) j Y) :
    let K := coefficient A c d
    (K-K*Y*K) j j = c j + (Aᵀ*rowResolvent A d Y*A) j j := by
  let W := Aᵀ*diagonal d*A
  let K := coefficient A c d
  have he : K-K*Y*K =
      diagonal c + Aᵀ*rowResolvent A d Y*A - diagonal c*(Y*K) - W*Y*diagonal c := by
    have hrow : Aᵀ*rowResolvent A d Y*A = W-W*Y*W := by
      unfold rowResolvent rowMap W
      rw [Matrix.mul_sub,Matrix.sub_mul]
      simp only [Matrix.mul_assoc]
    rw [hrow]
    change diagonal c+W - (diagonal c+W)*Y*(diagonal c+W) =
      diagonal c + (W-W*Y*W) - diagonal c*(Y*(diagonal c+W)) - W*Y*diagonal c
    rw [add_mul,add_mul,mul_add (W*Y),← Matrix.mul_assoc (diagonal c)]
    abel
  have h₁ : (Y*K) j j = 0 := by
    have hy := congrArg (fun A : Matrix κ κ ℝ => A j j)
      (show pivot j * (Y*K) = 0 by rw [← Matrix.mul_assoc,h.pivot_left,zero_mul])
    simpa only [pivot_mul,ite_true,Matrix.zero_apply] using hy
  have h₂ : (W*Y) j j = 0 := by
    have hy := congrArg (fun A : Matrix κ κ ℝ => A j j)
      (show W*Y*pivot j = 0 by rw [Matrix.mul_assoc,h.pivot_right,mul_zero])
    simpa only [mul_pivot,ite_true,Matrix.zero_apply] using hy
  change (K-K*Y*K) j j = _
  rw [he,Matrix.sub_apply,Matrix.sub_apply,Matrix.add_apply,diagonal_mul,mul_diagonal,
    h₁,h₂,mul_zero,zero_mul,sub_zero,sub_zero,diagonal_apply_eq]

theorem col_response (h : Principal (coefficient A c d) j Y)
    (hl : coefficient A c d * L = 1) {B b : ℝ} (hb : 0 < B)
    (hc : c j = 1/B-b) :
    L j j = response B ((Aᵀ*rowResolvent A d Y*A) j j-b) := by
  have h' := h.schur hl
  have he := col_diagonal h
  dsimp only at he
  rw [he,hc] at h'
  apply exact_response
  rw [show 1+B*((Aᵀ*rowResolvent A d Y*A) j j-b) =
      (1/B-b+(Aᵀ*rowResolvent A d Y*A) j j)*B by field_simp; ring,
    ← mul_assoc,h',one_mul]

omit [DecidableEq κ] in
theorem outer_resolvent (h : Outer (L-Y)) (A : Matrix ι κ ℝ) (d : ι → ℝ) :
    Outer (rowResolvent A d Y - rowResolvent A d L) := by
  unfold rowResolvent rowMap
  rw [sub_sub_sub_cancel_left,← Matrix.sub_mul,← Matrix.mul_sub]
  exact (h.left _).right _

theorem outer_col (h : Principal K j Y) (hl : K*L = 1) (A : Matrix ι κ ℝ) (d : ι → ℝ) :
    Outer (rowResolvent A d Y - rowResolvent A d L) := by
  apply outer_resolvent
  rw [h.update hl]
  exact ((pivot_outer _).left _).right _


/-- Both inputs to the deleted row resolvent can be computed after
zeroing the entire omitted column. -/
theorem padded_erase (A : Matrix ι κ ℝ) (c : κ → ℝ) (d : ι → ℝ) (j : κ) :
    padded (coefficient (A*keep j) c d) j = padded (coefficient A c d) j := by
  unfold padded coefficient
  rw [transpose_mul,keep_T,Matrix.mul_assoc _ Aᵀ,Matrix.mul_assoc (keep j) (Aᵀ*diagonal d),
    ← Matrix.mul_assoc (Aᵀ*diagonal d),← Matrix.mul_assoc (keep j) _ (keep j)]
  rw [mul_add,mul_add,← Matrix.mul_assoc (keep j) _ (keep j),← Matrix.mul_assoc (keep j) (keep j),keep_idem,add_mul,add_mul,
    Matrix.mul_assoc _ (keep j) (keep j),keep_idem]

theorem Principal.resolvent_erase (h : Principal K j Y) (A : Matrix ι κ ℝ) (d : ι → ℝ) :
    rowResolvent (A*keep j) d Y = rowResolvent A d Y := by
  unfold rowResolvent rowMap
  rw [transpose_mul,keep_T,Matrix.mul_assoc (diagonal d) (A*keep j),
    Matrix.mul_assoc A (keep j),h.left,Matrix.mul_assoc (keep j),
    ← Matrix.mul_assoc _ (keep j),Matrix.mul_assoc _ (A*Y) (keep j),
    Matrix.mul_assoc _ Y (keep j),h.right]
  simp only [Matrix.mul_assoc]

end RegularCapacity.Spectral
end
