import RegularCapacity.Spectral.Operator

/-!
# Dimension-free trace changes under deletion

The outer-product formulation includes the zero update. The argument
only needs operator bounds on the two matrices and works for either
sign of their difference.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Spectral

open Matrix

variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]

theorem energy_smul (t : ℝ) (x : ι → ℝ) : energy (t • x) = t^2 * energy x := by
  simp only [energy,Pi.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum]

theorem energy_sub (x y : ι → ℝ) :
    energy (x-y) ≤ 2 * energy x + 2 * energy y := by
  simp only [energy,Pi.sub_apply,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (x i+y i)]

theorem Bound.sub {A B : Matrix ι κ ℝ} {K J : ℝ} (ha : Bound A K) (hb : Bound B J) :
    Bound (A-B) (2*K+2*J) := by
  intro x
  rw [sub_mulVec]
  linarith [energy_sub (A *ᵥ x) (B *ᵥ x),ha x,hb x]

/-- Rank at most one, by an explicit factorization. -/
def Outer (A : Matrix ι κ ℝ) := ∃ x y, A = vecMulVec x y

omit [Fintype κ] [Fintype ν] in
theorem Outer.left {A : Matrix ι κ ℝ} (h : Outer A) (B : Matrix ν ι ℝ) : Outer (B*A) := by
  obtain ⟨x,y,rfl⟩ := h
  exact ⟨_,_,mul_vecMulVec _ _ _⟩

omit [Fintype ι] [Fintype ν] in
theorem Outer.right {A : Matrix ι κ ℝ} (h : Outer A) (B : Matrix κ ν ℝ) : Outer (A*B) := by
  obtain ⟨x,y,rfl⟩ := h
  exact ⟨_,_,vecMulVec_mul _ _ _⟩

theorem Outer.trace_sq {A : Matrix ι ι ℝ} {K : ℝ} (h : Outer A) (ha : Bound A K)
    (hk : 0 ≤ K) : A.trace ^ 2 ≤ K := by
  obtain ⟨x,y,rfl⟩ := h
  rw [trace_vecMulVec,dotProduct_comm]
  rcases (energy_nonneg x).eq_or_lt with hz|hp
  · have hl := sq_dot_le y x
    rw [← hz,mul_zero] at hl
    exact hl.trans hk
  have hmul : vecMulVec x y *ᵥ x = (y ⬝ᵥ x) • x := by
    rw [vecMulVec_mulVec]
    ext i
    simp [mul_comm]
  have h' := ha x
  rw [hmul,energy_smul] at h'
  exact le_of_mul_le_mul_right h' hp

theorem Outer.trace_sub {A B : Matrix ι ι ℝ} {K : ℝ} (h : Outer (A-B))
    (ha : Bound A K) (hb : Bound B K) (hk : 0 ≤ K) :
    |A.trace - B.trace| ≤ 2 * √K := by
  have hs := h.trace_sq (ha.sub hb) (by positivity)
  rw [Matrix.trace_sub] at hs
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,Real.sq_sqrt hk]
  linarith


variable [DecidableEq ι]

/-- Keep only the coordinate i. -/
def pivot (i : ι) : Matrix ι ι ℝ := diagonal (fun k => if k = i then 1 else 0)

omit [Fintype ι] in
theorem pivot_outer (i : ι) : Outer (pivot i) := by
  refine ⟨Pi.single i 1,Pi.single i 1,?_⟩
  ext a b
  simp only [pivot,diagonal_apply,vecMulVec_apply,Pi.single_apply]
  split_ifs <;> norm_num
  all_goals grind

omit [Fintype ι] in
theorem pivot_T (i : ι) : (pivot i)ᵀ = pivot i := diagonal_transpose _

omit [Fintype κ] in
theorem pivot_mul (A : Matrix ι κ ℝ) (i a : ι) (b : κ) :
    (pivot i*A) a b = if a = i then A i b else 0 := by
  rw [pivot,diagonal_mul]
  split <;> simp_all

omit [Fintype κ] in
theorem mul_pivot (A : Matrix κ ι ℝ) (i : ι) (a : κ) (b : ι) :
    (A*pivot i) a b = if b = i then A a i else 0 := by
  rw [pivot,mul_diagonal]
  split <;> simp_all

omit [Fintype κ] [Fintype ν] in
theorem mul_pivot_mul (A : Matrix κ ι ℝ) (B : Matrix ι ν ℝ) (i : ι) (a : κ) (b : ν) :
    (A*pivot i*B) a b = A a i * B i b := by
  rw [Matrix.mul_apply]
  simp [mul_pivot]

theorem pivot_idem (i : ι) : pivot i * pivot i = pivot i := by
  ext a b
  rw [pivot_mul]
  by_cases h : a = i
  · simp [h]
  · simp [pivot,diagonal_apply,h]


/-- Zero the coordinate i and keep all others. -/
def keep (i : ι) : Matrix ι ι ℝ := 1 - pivot i

omit [Fintype ι] in
theorem keep_T (i : ι) : (keep i)ᵀ = keep i := by simp [keep,pivot_T]

theorem keep_pivot (i : ι) : keep i * pivot i = 0 := by
  rw [keep,sub_mul,one_mul,pivot_idem,sub_self]

theorem pivot_keep (i : ι) : pivot i * keep i = 0 := by
  rw [keep,mul_sub,mul_one,pivot_idem,sub_self]

theorem keep_idem (i : ι) : keep i * keep i = keep i := by
  conv_lhs => rhs; rw [keep]
  rw [mul_sub,mul_one,keep_pivot,sub_zero]

theorem keep_bound (i : ι) : Bound (keep i) 1 := by
  have he : keep i = diagonal (fun k => if k = i then (0 : ℝ) else 1) := by
    ext a b
    simp only [keep,pivot,Matrix.sub_apply,Matrix.one_apply,diagonal_apply]
    split_ifs <;> norm_num
  rw [he]
  exact bound_diag (by intro k; split <;> norm_num)

end RegularCapacity.Spectral
end
