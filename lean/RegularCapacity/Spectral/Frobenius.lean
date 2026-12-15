import RegularCapacity.Spectral.Perturbation

/-!
# Frobenius perturbations

Orthogonal changes of coordinates preserve the error. A normalized
trace is controlled by the Frobenius error divided by the square root
of the dimension (and by the appropriate aspect ratio for row traces).
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Spectral

open Matrix

variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]

variable {A A' : Matrix ι κ ℝ} {B B' : Matrix κ ν ℝ} {E K J U V : ℝ}

theorem frobSq_nonneg (A : Matrix ι κ ℝ) : 0 ≤ frobSq A :=
  Finset.sum_nonneg fun _ _ => energy_nonneg _

theorem frobSq_sub (A B : Matrix ι κ ℝ) :
    frobSq (A-B) ≤ 2*frobSq A + 2*frobSq B := by
  simp only [frobSq,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  exact energy_sub (Aᵀ j) (Bᵀ j)

theorem frobSq_sub_comm (A B : Matrix ι κ ℝ) : frobSq (A-B) = frobSq (B-A) := by
  simp only [frobSq,energy,transpose_apply,Matrix.sub_apply]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

theorem frobSq_split (A B C : Matrix ι κ ℝ) :
    frobSq (A-C) ≤ 2*frobSq (A-B)+2*frobSq (B-C) := by
  have h := frobSq_sub (A-B) (C-B)
  rwa [sub_sub_sub_cancel_right,frobSq_sub_comm C B] at h

theorem Bound.frob [DecidableEq κ] (ha : Bound A K) :
    frobSq A ≤ Fintype.card κ * K := by
  have hu : ∀ j, energy (Aᵀ j) ≤ K := by
    intro j
    have h := ha (Pi.single j 1)
    rw [energy_single,mul_one,mulVec_single_one] at h
    exact h
  simpa only [frobSq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => hu j)

theorem diagonal_sq_le (F : Matrix ι ι ℝ) : (∑ i, F i i ^ 2) ≤ frobSq F := by
  apply Finset.sum_le_sum
  intro i _
  exact Finset.single_le_sum (f := fun j => Fᵀ i j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem trace_sq_le (F : Matrix ι ι ℝ) : F.trace ^ 2 ≤ Fintype.card ι * frobSq F := by
  have h := sq_dot_le (fun _ : ι => (1:ℝ)) (fun i => F i i)
  simp only [energy,dotProduct,one_mul,one_pow,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left (diagonal_sq_le F) (by positivity))

def FrobDiff (A B : Matrix ι κ ℝ) (E K : ℝ) := frobSq (A-B) ≤ K*E

theorem FrobDiff.symm (h : FrobDiff A A' E K) : FrobDiff A' A E K := by
  rw [FrobDiff,frobSq_sub_comm]
  exact h

theorem FrobDiff.transpose (h : FrobDiff A A' E K) : FrobDiff Aᵀ A'ᵀ E K := by
  rw [FrobDiff,← transpose_sub,frobSq_transpose]
  exact h

theorem FrobDiff.left (h : FrobDiff B B' E J) (ha : Bound A U) (hu : 0 ≤ U) :
    FrobDiff (A*B) (A*B') E (U*J) := by
  rw [FrobDiff,← Matrix.mul_sub,mul_assoc]
  exact (ha.frob_left _).trans (mul_le_mul_of_nonneg_left h hu)

theorem FrobDiff.right (h : FrobDiff A A' E K) (hb : Bound B V) (hv : 0 ≤ V) :
    FrobDiff (A*B) (A'*B) E (V*K) := by
  rw [FrobDiff,← Matrix.sub_mul,mul_assoc]
  exact (hb.frob_right hv _).trans (mul_le_mul_of_nonneg_left h hv)


theorem FrobDiff.chain {C : Matrix ι κ ℝ} (h : FrobDiff A A' E K) (h' : FrobDiff A' C E J) :
    FrobDiff A C E (2*K+2*J) := by
  unfold FrobDiff at *
  linarith only [frobSq_split A A' C,h,h']

theorem FrobDiff.sub {C C' : Matrix ι κ ℝ} (h : FrobDiff A A' E K)
    (h' : FrobDiff C C' E J) : FrobDiff (A-C) (A'-C') E (2*K+2*J) := by
  unfold FrobDiff at *
  rw [sub_sub_sub_comm (a := A)]
  linarith only [frobSq_sub (A-A') (C-C'),h,h']

theorem FrobDiff.mul (h : FrobDiff A A' E K) (h' : FrobDiff B B' E J)
    (ha : Bound A U) (hb : Bound B' V) (hu : 0 ≤ U) (hv : 0 ≤ V) :
    FrobDiff (A*B) (A'*B') E (productConstant U V K J) := by
  rw [productConstant,mul_comm K V]
  exact (h'.left ha hu).chain (h.right hb hv)

theorem FrobDiff.enlarge (h : FrobDiff A A' E K) {D : ℝ} (hk : 0 ≤ K) (hd : E ≤ D) :
    FrobDiff A A' D K := le_trans h (mul_le_mul_of_nonneg_left hd hk)

theorem OpDiff.frob [DecidableEq κ] {δ n : ℝ} (h : OpDiff A A' δ K) (hk : 0 ≤ K)
    (hm : (Fintype.card κ : ℝ) ≤ J*n) : FrobDiff A A' (n*δ^2) (J*K) := by
  unfold FrobDiff
  apply (Bound.frob h).trans
  calc
    _ ≤ J*n*(K*δ^2) := mul_le_mul_of_nonneg_right hm (by positivity)
    _ = _ := by ring

variable {F G X Y : Matrix ι ι ℝ}

theorem FrobDiff.inverses [DecidableEq ι] (h : FrobDiff F G E K)
    (hf : F*X = 1) (hg : G*Y = 1) (hx : Bound X U) (hy : Bound Y U) (hu : 0 ≤ U) :
    FrobDiff X Y E (U*(U*K)) := by
  have he := (h.symm.left hx hu).right hy hu
  unfold FrobDiff at he
  rw [← Matrix.sub_mul,← Matrix.mul_sub,Matrix.mul_assoc,sub_mul,
    hg,mul_sub,mul_one,← Matrix.mul_assoc,mul_eq_one_comm.mp hf,one_mul] at he
  exact he

theorem FrobDiff.normalized (h : FrobDiff F G E K) {n : ℝ} (hn : 0 < n)
    (hm : (Fintype.card ι : ℝ) ≤ J*n) :
    |F.trace/n-G.trace/n|^2 ≤ J*K*(E/n) := by
  rw [← sub_div,sq_abs,div_pow,← Matrix.trace_sub]
  have hi := (trace_sq_le (F-G)).trans
    (mul_le_mul hm h (frobSq_nonneg _) ((by positivity : 0 ≤ (Fintype.card ι : ℝ)).trans hm))
  calc
    _ ≤ J*n*(K*E)/n^2 := div_le_div_of_nonneg_right hi (sq_nonneg _)
    _ = _ := by field_simp


theorem frobSq_isometry [DecidableEq ι] {U : Matrix ι ι ℝ} (hu : Uᵀ*U = 1)
    (A : Matrix ι κ ℝ) : frobSq (U*A) = frobSq A := by
  rw [frobSq_trace,transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Uᵀ,
    hu,Matrix.one_mul,frobSq_trace]

theorem frobSq_isometry_right [DecidableEq ι] {U : Matrix ι ι ℝ} (hu : U*Uᵀ = 1)
    (A : Matrix κ ι ℝ) : frobSq (A*U) = frobSq A := by
  rw [← frobSq_transpose,transpose_mul,
    frobSq_isometry (U := Uᵀ) (by rw [transpose_transpose,hu]),frobSq_transpose]

theorem Spectrum.frob_coordinates [DecidableEq ι] (s : Spectrum F) (G : Matrix ι ι ℝ) :
    frobSq (s.Uᵀ*G*s.U) = frobSq G := by
  rw [frobSq_isometry_right s.right,frobSq_isometry (by rw [transpose_transpose,s.right])]

theorem Spectrum.frob_apply [DecidableEq ι] (s : Spectrum F) (f : ι → ℝ) :
    frobSq (s.applyDiag f) = ∑ i, f i^2 := by
  rw [applyDiag,frobSq_isometry_right (by rw [transpose_transpose,s.left]),frobSq_isometry s.left,
    frobSq_trace,diagonal_transpose,diagonal_mul_diagonal,trace_diagonal]
  simp only [sq]

end RegularCapacity.Spectral
end
