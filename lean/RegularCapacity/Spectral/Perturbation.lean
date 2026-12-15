import RegularCapacity.Spectral.Gap

/-!
# Quantitative perturbations of finite matrices

`OpDiff A B δ K` bounds the squared operator norm of the difference
by K δ². Keeping the factor δ² separate makes the constants independent
of the mesh and the matrix dimensions.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Spectral

open Matrix

variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]

def OpDiff (A B : Matrix ι κ ℝ) (δ K : ℝ) := Bound (A-B) (K*δ^2)

variable {A A' : Matrix ι κ ℝ} {B B' : Matrix κ ν ℝ} {δ K J U V : ℝ}

theorem OpDiff.refl (A : Matrix ι κ ℝ) (δ : ℝ) : OpDiff A A δ 0 := by
  intro x
  simp [energy]

theorem OpDiff.symm (h : OpDiff A A' δ K) : OpDiff A' A δ K := by
  intro x
  rw [← neg_sub,Matrix.neg_mulVec]
  simpa only [energy,Pi.neg_apply,neg_sq] using h x

theorem OpDiff.sub (h : OpDiff A A' δ K) {C C' : Matrix ι κ ℝ}
    (hh : OpDiff C C' δ J) : OpDiff (A-C) (A'-C') δ (2*K+2*J) := by
  unfold OpDiff
  rw [sub_sub_sub_comm (a := A),show (2*K+2*J)*δ^2 = 2*(K*δ^2)+2*(J*δ^2) by ring]
  exact Bound.sub h hh

theorem OpDiff.add (h : OpDiff A A' δ K) {C C' : Matrix ι κ ℝ}
    (hh : OpDiff C C' δ J) : OpDiff (A+C) (A'+C') δ (2*K+2*J) := by
  unfold OpDiff
  rw [show A+C-(A'+C') = (A-A')-(C'-C) by abel,
    show (2*K+2*J)*δ^2 = 2*(K*δ^2)+2*(J*δ^2) by ring]
  exact Bound.sub h hh.symm

theorem OpDiff.transpose (h : OpDiff A A' δ K) (hk : 0 ≤ K) :
    OpDiff Aᵀ A'ᵀ δ K := by
  unfold OpDiff
  rw [← transpose_sub]
  exact Bound.transpose h (by positivity)

theorem OpDiff.left (h : OpDiff B B' δ J) (ha : Bound A U) (hu : 0 ≤ U) :
    OpDiff (A*B) (A*B') δ (U*J) := by
  unfold OpDiff
  rw [← Matrix.mul_sub,mul_assoc]
  exact ha.mul h hu

theorem OpDiff.right (h : OpDiff A A' δ K) (hb : Bound B V) (hk : 0 ≤ K) :
    OpDiff (A*B) (A'*B) δ (K*V) := by
  unfold OpDiff
  rw [← Matrix.sub_mul,mul_right_comm K]
  exact Bound.mul h hb (by positivity)

def productConstant (U V K J : ℝ) := 2*(U*J)+2*(K*V)

theorem OpDiff.mul (h : OpDiff A A' δ K) (hh : OpDiff B B' δ J)
    (ha : Bound A U) (hb : Bound B' V) (hu : 0 ≤ U) (hk : 0 ≤ K) :
    OpDiff (A*B) (A'*B') δ (productConstant U V K J) := by
  have he := (hh.left ha hu).add (h.right hb hk)
  unfold OpDiff at he ⊢
  rw [show A*B+A*B'-(A*B'+A'*B') = A*B-A'*B' by abel] at he
  exact he


variable {F G X Y : Matrix ι ι ℝ}

theorem OpDiff.inverses [DecidableEq ι] (h : OpDiff F G δ K) (hk : 0 ≤ K)
    (hf : F*X = 1) (hg : G*Y = 1) (hx : Bound X U) (hy : Bound Y U) (hu : 0 ≤ U) :
    OpDiff X Y δ (U*K*U) := by
  have he := (h.symm.left hx hu).right hy (mul_nonneg hu hk)
  unfold OpDiff at he
  rw [← Matrix.sub_mul,← Matrix.mul_sub,Matrix.mul_assoc,sub_mul,
    hg,mul_sub,mul_one,← Matrix.mul_assoc,mul_eq_one_comm.mp hf,one_mul] at he
  exact he

theorem Bound.entry [DecidableEq κ] (ha : Bound A K) (i : ι) (j : κ) :
    |A i j| ≤ √K := by
  have he := ha (Pi.single j 1)
  rw [mulVec_single_one,energy_single,mul_one] at he
  have hi : A i j ^ 2 ≤ energy (A.col j) := Finset.single_le_sum
    (f := fun k => A.col j k ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  exact Real.abs_le_sqrt (hi.trans he)

theorem OpDiff.entry [DecidableEq κ] (ha : OpDiff A A' δ K)
    (hd : 0 ≤ δ) (hk : 0 ≤ K) (i : ι) (j : κ) :
    |A i j - A' i j| ≤ √K * δ := by
  rw [← Real.sqrt_sq hd,← Real.sqrt_mul hk]
  exact Bound.entry ha i j

theorem OpDiff.trace [DecidableEq ι] (ha : OpDiff F G δ K)
    (hd : 0 ≤ δ) (hk : 0 ≤ K) :
    |F.trace-G.trace| ≤ (Fintype.card ι : ℝ) * (√K*δ) := by
  rw [Matrix.trace,Matrix.trace,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa only [diag_apply,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => ha.entry hd hk i i)

theorem OpDiff.normalized [DecidableEq ι] (ha : OpDiff F G δ K)
    (hd : 0 ≤ δ) (hk : 0 ≤ K) {n : ℝ} (hn : 0 < n)
    (hj : (Fintype.card ι : ℝ)/n ≤ J) : |F.trace/n-G.trace/n| ≤ J*√K*δ := by
  rw [← sub_div,abs_div,abs_of_pos hn,mul_assoc]
  calc
    _ ≤ (Fintype.card ι : ℝ)*(√K*δ)/n :=
      div_le_div_of_nonneg_right (ha.trace hd hk) hn.le
    _ = ((Fintype.card ι : ℝ)/n)*(√K*δ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hj (by positivity)

theorem OpDiff.diag [DecidableEq ι] {x y : ι → ℝ} (h : ∀ i, |x i - y i| ≤ K*δ) :
    OpDiff (diagonal x) (diagonal y) δ (K^2) := by
  unfold OpDiff
  rw [diagonal_sub,← mul_pow]
  apply bound_diag
  intro i
  exact sq_le_sq.mpr ((h i).trans (le_abs_self _))

end RegularCapacity.Spectral
end
