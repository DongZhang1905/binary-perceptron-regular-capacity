import RegularCapacity.Spectral.Equations
import RegularCapacity.Spectral.Truncation

/-!
# Uniform inverse bounds from a quadratic gap

The gap for the full matrix gives the same gap on each principal
subspace. Padding only inserts the eigenvalue one. The estimates for
row deletions use the corresponding separate gap assumption.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Spectral

open Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable [DecidableEq ι] [DecidableEq κ]

def Gap (F : Matrix κ κ ℝ) (c : ℝ) := ∀ v, c * energy v ≤ v ⬝ᵥ F *ᵥ v

variable {F : Matrix κ κ ℝ} {c a : ℝ}

omit [DecidableEq κ] in
theorem Gap.mono (h : Gap F c) (ha : a ≤ c) : Gap F a := fun v =>
  (mul_le_mul_of_nonneg_right ha (energy_nonneg v)).trans (h v)

omit [DecidableEq κ] in
theorem energy_pos {v : κ → ℝ} (hv : v ≠ 0) : 0 < energy v :=
  lt_of_le_of_ne (energy_nonneg v) fun h => hv (dotProduct_self_eq_zero.mp
    ((energy_dot v).symm.trans h.symm))

theorem Gap.inverse (h : Gap F c) (hc : 0 < c) : F * F⁻¹ = 1 := by
  apply Matrix.mul_nonsing_inv
  apply isUnit_iff_ne_zero.mpr
  intro hz
  obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  have hl := h v
  rw [he,dotProduct_zero] at hl
  exact (mul_pos hc (energy_pos hv)).not_ge hl

theorem Gap.inv_bound (h : Gap F c) (hc : 0 < c) : Bound F⁻¹ (1/c^2) := by
  intro x
  let y := F⁻¹ *ᵥ x
  have hl := h y
  rw [show F *ᵥ y = x by rw [show y = F⁻¹ *ᵥ x from rfl,mulVec_mulVec,h.inverse hc,one_mulVec]] at hl
  have hu := (pow_le_pow_left₀ (mul_nonneg hc.le (energy_nonneg y)) hl 2).trans (sq_dot_le y x)
  change energy y ≤ 1/c^2 * energy x
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)]
  rcases (energy_nonneg y).eq_or_lt with hz|hp
  · rw [← hz,zero_mul]; exact energy_nonneg x
  exact le_of_mul_le_mul_left (by linarith) hp

omit [DecidableEq ι] [DecidableEq κ] in
theorem congruence (A : Matrix ι κ ℝ) (K : Matrix ι ι ℝ) (v : κ → ℝ) :
    v ⬝ᵥ (Aᵀ*K*A) *ᵥ v = (A *ᵥ v) ⬝ᵥ K *ᵥ (A *ᵥ v) := by
  rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_transpose_mulVec,dotProduct_comm]

theorem Gap.padded (h : Gap F c) (hc : c ≤ 1) (j : κ) :
    Gap (RegularCapacity.Spectral.padded F j) c := by
  intro v
  have hq : energy (keep j *ᵥ v) = energy v - v ⬝ᵥ pivot j *ᵥ v := by
    rw [energy_mul,keep_T,keep_idem,keep,sub_mulVec,one_mulVec,dotProduct_sub,energy_dot]
  have hp : 0 ≤ v ⬝ᵥ pivot j *ᵥ v := by
    have h' := energy_nonneg (pivot j *ᵥ v)
    rwa [energy_mul,pivot_T,pivot_idem] at h'
  have hg := h (keep j *ᵥ v)
  rw [hq] at hg
  have he := congruence (keep j) F v
  rw [keep_T] at he
  rw [RegularCapacity.Spectral.padded,add_mulVec,dotProduct_add,he]
  linarith [mul_le_of_le_one_left hp hc]


theorem energy_single (j : κ) : energy (Pi.single j (1 : ℝ)) = 1 := by
  rw [energy_dot]
  simp

theorem Gap.diagonal (h : Gap F c) (j : κ) : c ≤ F j j := by
  have he := h (Pi.single j (1 : ℝ))
  rw [energy_single,mul_one,mulVec_single_one] at he
  simpa using he

theorem Gap.eigenvalues (h : Gap F c) (s : Spectrum F) (j : κ) : c ≤ s.d j := by
  have he : Gap (s.Uᵀ*F*s.U) c := by
    intro v
    rw [congruence,← isometry_energy s.left v]
    exact h _
  simpa only [s.coordinates,diagonal_apply_eq] using he.diagonal j

theorem Gap.smallCount (h : Gap F c) (s : Spectrum F) : s.smallCount c = 0 := by
  simp [Spectrum.smallCount,not_lt.mpr (h.eigenvalues s _)]

variable {A : Matrix ι κ ℝ} {B : κ → ℝ} {r : ι → ℝ} {n η M : ℝ}

def lowerGap (η c : ℝ) := min 1 (c*η^2)

theorem lowerGap_pos (hp : 0 < η) (hc : 0 < c) : 0 < lowerGap η c := by
  unfold lowerGap
  positivity

theorem Gap.coeff (hg : Gap (whiten A n B r) c)
    (had : Admissible n η B r) (hp : 0 < η) (hc : 0 < c) :
    Gap (linCoeff A n B r) (lowerGap η c) := by
  apply Gap.mono _ (min_le_right _ _)
  intro v
  let x := invRoot B *ᵥ v
  have hx : rootMat B *ᵥ x = v := by
    rw [show x = invRoot B *ᵥ v from rfl,mulVec_mulVec,
      (roots_cancel (had.column_pos hp)).1,one_mulVec]
  have he := congruence (rootMat B) (linCoeff A n B r) x
  rw [rootMat_T,hx] at he
  have hu := had.root_bound hp x
  rw [hx,one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)] at hu
  rw [← he,mul_assoc,mul_comm (η^2)]
  exact (mul_le_mul_of_nonneg_left hu hc.le).trans (hg x)

theorem Gap.unclip (hg : Gap (whiten A n B r) c) (s : Spectrum (whiten A n B r))
    (hb : ∀ j, 0 < B j) (hc : 0 < c) : invCol A n B r = clippedL s c := by
  have hz : s.shift c = 0 := by
    simp [Spectrum.shift,Spectrum.applyDiag,max_eq_right (hg.eigenvalues s _)]
  have ht := clipped_inverse s hc hb
  rw [correction,hz,Matrix.mul_zero,Matrix.zero_mul,add_zero] at ht
  exact Matrix.inv_eq_right_inv ht

end RegularCapacity.Spectral
end
