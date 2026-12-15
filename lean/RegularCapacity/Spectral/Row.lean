import RegularCapacity.Spectral.RankOne
import RegularCapacity.Spectral.Branch
import RegularCapacity.Spectral.Square

/-!
# Exact row and column deletion

Use zero padding to keep the index types fixed. A deleted column has a
unit diagonal in the padded coefficient, and its inverse is projected
back to the retained coordinates. No inverse of a row weight is needed.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Spectral

open Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable [DecidableEq ι] [DecidableEq κ]

variable {A : Matrix ι κ ℝ} {c : κ → ℝ} {d : ι → ℝ}
variable {K L Y : Matrix κ κ ℝ}

theorem diagonal_pivot (d : ι → ℝ) (i : ι) : pivot i * diagonal d = diagonal d * pivot i := by
  ext a b
  rw [pivot_mul,mul_pivot]
  simp only [diagonal_apply]
  split_ifs <;> grind

theorem diagonal_keep (d : ι → ℝ) (i : ι) : keep i * diagonal d = diagonal d * keep i := by
  rw [keep,sub_mul,mul_sub,one_mul,mul_one,diagonal_pivot]

omit [Fintype κ] in
/-- The deleted matrix depends on no entries of row i. -/
theorem row_remove (A : Matrix ι κ ℝ) (c : κ → ℝ) (d : ι → ℝ) (i : ι) :
    coefficient A c d - coefficient (keep i*A) c d = Aᵀ * diagonal d * pivot i * A := by
  rw [coefficient,coefficient,add_sub_add_left_eq_sub,transpose_mul,keep_T]
  rw [Matrix.mul_assoc Aᵀ (keep i),diagonal_keep,← Matrix.mul_assoc Aᵀ (diagonal d) (keep i),
    ← Matrix.mul_assoc _ (keep i) A,Matrix.mul_assoc _ (keep i) (keep i),keep_idem]
  rw [keep,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,sub_sub_cancel]

theorem row_update (i : ι) (hl : coefficient A c d * L = 1)
    (hy : coefficient (keep i*A) c d * Y = 1) :
    Y-L = L*Aᵀ*diagonal d*pivot i*(A*Y) := by
  calc
    _ = L * (coefficient A c d - coefficient (keep i*A) c d) * Y := by
      rw [mul_sub,sub_mul,mul_eq_one_comm.mp hl,one_mul,Matrix.mul_assoc,hy,mul_one]
    _ = _ := by rw [row_remove]; simp only [Matrix.mul_assoc]

theorem outer_row (i : ι) (hl : coefficient A c d * L = 1)
    (hy : coefficient (keep i*A) c d * Y = 1) : Outer (Y-L) := by
  rw [row_update i hl hy]
  exact ((pivot_outer i).left _).right _

theorem row_identity (i : ι) (hl : coefficient A c d * L = 1)
    (hy : coefficient (keep i*A) c d * Y = 1) :
    (A*Y*Aᵀ) i i - (A*L*Aᵀ) i i = (A*L*Aᵀ) i i*d i*(A*Y*Aᵀ) i i := by
  have he : A*Y*Aᵀ-A*L*Aᵀ = (A*L*Aᵀ*diagonal d)*pivot i*(A*Y*Aᵀ) := by
    rw [← Matrix.sub_mul,← Matrix.mul_sub,row_update i hl hy]
    simp only [Matrix.mul_assoc]
  rw [← Matrix.sub_apply,he,mul_pivot_mul,mul_diagonal]

omit [DecidableEq κ] in
theorem row_diagonal (A : Matrix ι κ ℝ) (d : ι → ℝ) (L : Matrix κ κ ℝ) (i : ι) :
    rowResolvent A d L i i = d i - d i*(A*L*Aᵀ) i i*d i := by
  unfold rowResolvent rowMap
  rw [Matrix.sub_apply,diagonal_apply_eq,← Matrix.mul_assoc,mul_diagonal,
    Matrix.mul_assoc (diagonal d),Matrix.mul_assoc (diagonal d),diagonal_mul]


theorem exact_response {x y b : ℝ} (h : y*(1 + b*x) = b) : y = response b x := by
  have he : 1 + b*x ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at h
    rw [← h,zero_mul,add_zero] at hz
    exact one_ne_zero hz
  exact (eq_div_iff he).mpr h

theorem row_fraction {p q d r : ℝ} (h : q-p = p*d*q) (hr : r < 1)
    (hd : d = penalty r) : d - d*p*d = response r (q-1) := by
  have h₁ : (d-d*p*d)*(1+d*q) = d := by
    linarith only [congrArg (fun x => d^2*x) h]
  have h₂ : d*(1-r) = r := by
    rw [hd,penalty,div_mul_cancel₀ _ (by linarith)]
  apply exact_response
  rw [show 1+r*(q-1) = (1+d*q)*(1-r) by linarith only [congrArg (fun x => x*q) h₂],
    ← mul_assoc,h₁,h₂]

theorem row_response (i : ι) (hl : coefficient A c d * L = 1)
    (hy : coefficient (keep i*A) c d * Y = 1)
    {r : ℝ} (hr : r < 1) (hd : d i = penalty r) :
    rowResolvent A d L i i = response r ((A*Y*Aᵀ) i i-1) := by
  rw [row_diagonal]
  exact row_fraction (row_identity i hl hy) hr hd

end RegularCapacity.Spectral
end
