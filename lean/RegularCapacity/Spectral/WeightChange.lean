import RegularCapacity.Spectral.Perturbation
import RegularCapacity.Spectral.Fixed

/-!
# Stability under changes of the two weight arrays

The same sup norm estimates apply on the deterministic time mesh and
on a net of all admissible weights. The row and column dimensions may
be different throughout.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Spectral

open Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable [DecidableEq ι] [DecidableEq κ]

variable {A : Matrix ι κ ℝ} {B B' : κ → ℝ} {r r' : ι → ℝ} {η n M δ : ℝ}

def Near (x y : ι → ℝ) (δ : ℝ) := ∀ i, |x i-y i| ≤ δ

omit [Fintype ι] [DecidableEq ι] in
theorem Near.refl (x : ι → ℝ) (hd : 0 ≤ δ) : Near x x δ := by
  intro i
  simpa using hd

omit [Fintype ι] [DecidableEq ι] in
theorem Near.symm (h : Near r r' δ) : Near r' r δ :=
  fun i => by rw [abs_sub_comm]; exact h i

omit [DecidableEq ι] in
theorem Near.average (h : Near r r' δ) (hn : 0 < n) (hd : 0 ≤ δ)
    (hm : (Fintype.card ι : ℝ)/n ≤ M) :
    |avg n r - avg n r'| ≤ M*δ := by
  rw [← avg_sub]
  apply (abs_avg_le hn _).trans
  apply (avg_mono (g := fun _ => δ) hn.le h).trans
  rw [avg_const]
  exact mul_le_mul_of_nonneg_right hm hd

omit [DecidableEq ι] [DecidableEq κ] in
theorem Admissible.time_near (ha : Admissible n η B r) (hp : 0 < η)
    {t u : ℝ} (h : |t-u| ≤ δ) : Near (Spectral.tilt r t) (Spectral.tilt r u) δ := by
  intro i
  rw [Spectral.tilt,Spectral.tilt,← sub_mul,abs_mul,abs_of_nonneg (ha.rows i).1]
  exact (mul_le_of_le_one_right (abs_nonneg _) (by linarith [(ha.rows i).2])).trans h

theorem reciprocal_sub {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : a*b*x = y) (hs : |y| ≤ δ) {c : ℝ} (hc : 0 < c) (hl : c ≤ a*b) :
    |x| ≤ 1/c*δ := by
  rw [← h,abs_mul,abs_of_pos (mul_pos ha hb)] at hs
  rw [one_div,inv_mul_eq_div,le_div_iff₀ hc,mul_comm]
  exact (mul_le_mul_of_nonneg_right hl (abs_nonneg _)).trans hs

omit [DecidableEq κ] in
theorem penalty_diff (ha : Admissible n η B r) (hb : Admissible n η B' r')
    (hp : 0 < η) (hr : Near r r' δ) :
    OpDiff (diagonal (penalty ∘ r)) (diagonal (penalty ∘ r')) δ ((1/η^2)^2) := by
  apply OpDiff.diag
  intro i
  have h₁ : η ≤ 1-r i := by linarith [(ha.rows i).2]
  have h₂ : η ≤ 1-r' i := by linarith [(hb.rows i).2]
  have h₃ := hp.trans_le h₁
  have h₄ := hp.trans_le h₂
  apply reciprocal_sub h₃ h₄ _ (hr i) (sq_pos_of_pos hp)
    (by rw [sq]; exact mul_le_mul h₁ h₂ hp.le h₃.le)
  simp only [Function.comp_apply,penalty]
  field_simp
  ring


omit [DecidableEq ι] in
theorem cost_diff (ha : Admissible n η B r) (hb : Admissible n η B' r')
    (hp : 0 < η) (hn : 0 < n) (hd : 0 ≤ δ) (hm : (Fintype.card ι : ℝ)/n ≤ M)
    (hB : Near B B' δ) (hr : Near r r' δ) :
    OpDiff (diagonal (diagonalCost n B r)) (diagonal (diagonalCost n B' r')) δ
      ((1/(η/2)^2+M)^2) := by
  apply OpDiff.diag
  intro j
  have h₁ := ha.column_pos hp j
  have h₂ := hb.column_pos hp j
  have hi : |1/B j - 1/B' j| ≤ 1/(η/2)^2*δ := by
    apply reciprocal_sub h₁ h₂ _ (hB.symm j) (by positivity)
      (by rw [sq]; exact mul_le_mul (ha.low j) (hb.low j) (by positivity) h₁.le)
    field_simp
  rw [diagonalCost,diagonalCost,sub_sub_sub_comm,add_mul]
  exact (abs_sub _ _).trans (add_le_add hi (hr.average hn hd hm))

def coeffModulus (η M : ℝ) :=
  2*(1/(η/2)^2+M)^2 + 2*(M*((1/η^2)^2)*M)

theorem coeffModulus_nonneg (η : ℝ) (hm : 0 ≤ M) : 0 ≤ coeffModulus η M := by
  unfold coeffModulus
  positivity

theorem coefficient_diff (ha : Admissible n η B r) (hb : Admissible n η B' r')
    (hp : 0 < η) (hn : 0 < n) (hd : 0 ≤ δ) (hm : (Fintype.card ι : ℝ)/n ≤ M)
    (hB : Near B B' δ) (hr : Near r r' δ) (hA : Bound A M) :
    OpDiff (linCoeff A n B r) (linCoeff A n B' r') δ (coeffModulus η M) := by
  have hm' : 0 ≤ M := (by positivity : 0 ≤ (Fintype.card ι : ℝ)/n).trans hm
  have he := (penalty_diff ha hb hp hr).left (hA.transpose hm') hm'
  exact (cost_diff ha hb hp hn hd hm hB hr).add (he.right hA (by positivity))

omit [DecidableEq ι] in
theorem root_diff (ha : Admissible n η B r) (hb : Admissible n η B' r')
    (hp : 0 < η) (hB : Near B B' δ) :
    OpDiff (rootMat B) (rootMat B') δ ((1/√(η/2))^2) := by
  apply OpDiff.diag
  intro j
  have h₁ := ha.column_pos hp j
  have h₂ := hb.column_pos hp j
  have h : √(B j)+√(B' j) > 0 := by positivity
  apply reciprocal_sub h zero_lt_one _ (hB j) (by positivity)
    (by rw [mul_one]; exact (Real.sqrt_le_sqrt (ha.low j)).trans (le_add_of_nonneg_right
      (Real.sqrt_nonneg _)))
  rw [mul_one,← sq_sub_sq,Real.sq_sqrt h₁.le,Real.sq_sqrt h₂.le]

end RegularCapacity.Spectral
end
