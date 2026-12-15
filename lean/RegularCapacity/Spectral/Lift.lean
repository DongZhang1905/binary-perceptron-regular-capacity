import RegularCapacity.Spectral.Frobenius

/-!
# A nearby matrix with a gap

An orthogonal change of basis writes the reference gap on the diagonal
in the perturbed eigenbasis. The squared Frobenius error bounds both
the total squared lift and the number of eigenvalues a fixed distance
below the reference gap.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Spectral

open Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable [DecidableEq ι] [DecidableEq κ]

variable {F G H : Matrix κ κ ℝ} {a b c K E : ℝ}

omit [DecidableEq κ] in
theorem Bound.quadratic (h : Bound F K) (x : κ → ℝ) :
    |x ⬝ᵥ F *ᵥ x| ≤ √K * energy x := by
  have hx := energy_nonneg x
  have he := (sq_dot_le x (F *ᵥ x)).trans (mul_le_mul_of_nonneg_left (h x) hx)
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hx)
  rw [sq_abs,mul_pow]
  by_cases hk : 0 ≤ K
  · rw [Real.sq_sqrt hk]
    linarith
  linarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hk) (sq_nonneg (energy x)),
    mul_nonneg (sq_nonneg √K) (sq_nonneg (energy x))]

omit [DecidableEq κ] in
theorem Gap.add_error (hg : Gap G b) (he : Bound H K) : Gap (G+H) (b-√K) := by
  intro x
  rw [add_mulVec,dotProduct_add]
  linarith only [hg x,(abs_le.mp (he.quadratic x)).1]

theorem Spectrum.shift_sq (s : Spectrum F) (hg : Gap G c) :
    frobSq (s.shift c) ≤ frobSq (F-G) := by
  rw [Spectrum.shift,s.frob_apply,← s.frob_coordinates (F-G)]
  apply le_trans _ (diagonal_sq_le _)
  have hdiag : Gap (s.Uᵀ*G*s.U) c := by
    intro v
    rw [congruence,← isometry_energy s.left v]
    exact hg _
  rw [Matrix.mul_sub,Matrix.sub_mul,s.coordinates]
  apply Finset.sum_le_sum
  intro j _
  rw [Matrix.sub_apply,diagonal_apply_eq]
  rcases le_total c (s.d j) with h|h
  · rw [max_eq_right h,sub_self,zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _
  · rw [max_eq_left h,sub_sq_comm (s.d j)]
    exact pow_le_pow_left₀ (sub_nonneg.mpr h) (sub_le_sub_right (hdiag.diagonal j) _) 2

theorem Spectrum.count_sq (s : Spectrum F) (hg : Gap G b) (ha : a ≤ b) :
    (s.smallCount a : ℝ) * (b-a)^2 ≤ frobSq (F-G) := by
  apply le_trans _ (s.shift_sq hg)
  rw [Spectrum.shift,s.frob_apply,Spectrum.smallCount]
  let S := Finset.univ.filter fun j => s.d j < a
  calc
    _ = ∑ _i ∈ S, (b-a)^2 := by simp [S]
    _ ≤ ∑ i ∈ S, (max b (s.d i) - s.d i)^2 := by
      apply Finset.sum_le_sum
      intro i hi
      have hl := (Finset.mem_filter.mp hi).2
      rw [max_eq_left (hl.le.trans ha)]
      exact pow_le_pow_left₀ (sub_nonneg.mpr ha) (by linarith) _
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => sq_nonneg _)


theorem Gap.raised_eq (hg : Gap G c) (s : Spectrum G) : s.raised c = G := by
  rw [Spectrum.raised,show (fun i => max c (s.d i)) = s.d from
    funext fun i => max_eq_right (hg.eigenvalues s i),s.apply_self]

theorem Spectrum.raised_diff (s : Spectrum F) (hg : Gap G c)
    (he : FrobDiff F G E K) : FrobDiff (s.raised c) G E (4*K) := by
  have hu := frobSq_sub (F-G) (0-s.shift c)
  rw [show F-G-(0-s.shift c) = s.raised c-G by rw [← s.add_shift]; abel,
    frobSq_sub_comm 0,sub_zero] at hu
  unfold FrobDiff at *
  linarith only [he,hu,s.shift_sq hg]

def clipModulus (c K : ℝ) := (1/c^2)*((1/c^2)*(4*K))

theorem Spectrum.raisedInv_diff (s : Spectrum F) (s' : Spectrum G)
    (hg : Gap G c) (hc : 0 < c) (he : FrobDiff F G E K) :
    FrobDiff (s.raisedInv c) (s'.raisedInv c) E (clipModulus c K) := by
  have hh := s.raised_diff hg he
  have hi := s'.raised_inv c hc
  rw [hg.raised_eq s'] at hi
  exact hh.inverses (s.raised_inv c hc) hi (s.raisedInv_bound c hc)
    (s'.raisedInv_bound c hc) (by positivity)

theorem Spectrum.count_of_perturbation (s : Spectrum F) {γ R : ℝ} (hp : 0 < γ)
    (hg : Gap G γ) (hm : Bound (F-H) K) (hk : √K ≤ γ/4)
    (hr : frobSq (H-G) ≤ R) :
    (s.smallCount (γ/2) : ℝ) * (γ/4)^2 ≤ R := by
  have he := (hg.add_error hm).mono (show 3*γ/4 ≤ γ-√K by linarith)
  have hi := s.count_sq he (show γ/2 ≤ 3*γ/4 by linarith)
  rw [show F-(G+(F-H)) = H-G by abel,show 3*γ/4-γ/2 = γ/4 by ring] at hi
  exact hi.trans hr

end RegularCapacity.Spectral
end
