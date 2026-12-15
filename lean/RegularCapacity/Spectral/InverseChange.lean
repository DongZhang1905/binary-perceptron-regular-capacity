import RegularCapacity.Spectral.WeightChange

/-!
# Stability of the two deleted resolvents

The inverse identity is used only between matrices with a positive
gap. All constants are independent of the number of rows and columns.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Spectral

open Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable [DecidableEq ι] [DecidableEq κ]

variable {A : Matrix ι κ ℝ} {B B' : κ → ℝ} {r r' : ι → ℝ} {η n M δ c : ℝ}

def invModulus (η c M : ℝ) := invBudget η c * coeffModulus η M * invBudget η c

theorem invModulus_nonneg (η c : ℝ) (hm : 0 ≤ M) : 0 ≤ invModulus η c M := by
  have h := coeffModulus_nonneg η hm
  unfold invModulus invBudget
  positivity

theorem Gaps.inv_diff (h : Gaps A n c B r) (h' : Gaps A n c B' r')
    (ha : Admissible n η B r) (hb : Admissible n η B' r')
    (hp : 0 < η) (hc : 0 < c) (hn : 0 < n) (hd : 0 ≤ δ)
    (hm : (Fintype.card ι : ℝ)/n ≤ M) (hB : Near B B' δ) (hr : Near r r' δ)
    (hA : Bound A M) (i : ι) :
    OpDiff (invCol (keep i*A) n B r) (invCol (keep i*A) n B' r') δ (invModulus η c M) := by
  have hm' : 0 ≤ M := (by positivity : 0 ≤ (Fintype.card ι : ℝ)/n).trans hm
  have hA' : Bound (keep i*A) M := by simpa using (keep_bound i).mul hA zero_le_one
  have he := coefficient_diff ha hb hp hn hd hm hB hr hA'
  have hx := (h.rows i).coeff ha hp hc
  have hy := (h'.rows i).coeff hb hp hc
  have hpos := lowerGap_pos hp hc
  exact he.inverses (coeffModulus_nonneg _ hm') (hx.inverse hpos) (hy.inverse hpos)
    (hx.inv_bound hpos) (hy.inv_bound hpos) (by unfold invBudget; positivity)

theorem padded_diff {F G : Matrix κ κ ℝ} {K : ℝ} (h : OpDiff F G δ K)
    (hk : 0 ≤ K) (j : κ) : OpDiff (padded F j) (padded G j) δ K := by
  have he := (h.left (keep_bound j) zero_le_one).right (keep_bound j) (by positivity)
  unfold OpDiff padded
  rw [add_sub_add_right_eq_sub]
  simpa only [OpDiff,one_mul,mul_one] using he

theorem Gap.minor_bound (h : Gap (whiten A n B r) c) (ha : Admissible n η B r)
    (hp : 0 < η) (hc : 0 < c) (j : κ) :
    Bound (minorInv A n B r j) (invBudget η c) := by
  have he := ((h.coeff ha hp hc).padded (min_le_left _ _) j).inv_bound (lowerGap_pos hp hc)
  have hi := (keep_bound j).mul he zero_le_one
  simpa only [minorInv,invBudget,one_mul,mul_one] using hi.mul (keep_bound j) (by positivity)

theorem minor_diff (h : Gap (whiten A n B r) c) (h' : Gap (whiten A n B' r') c)
    (ha : Admissible n η B r) (hb : Admissible n η B' r')
    (hp : 0 < η) (hc : 0 < c) (hn : 0 < n) (hd : 0 ≤ δ)
    (hm : (Fintype.card ι : ℝ)/n ≤ M) (hB : Near B B' δ) (hr : Near r r' δ)
    (hA : Bound A M) (j : κ) :
    OpDiff (minorInv A n B r j) (minorInv A n B' r' j) δ (invModulus η c M) := by
  have hm' : 0 ≤ M := (by positivity : 0 ≤ (Fintype.card ι : ℝ)/n).trans hm
  have hk := coeffModulus_nonneg η hm'
  have he := padded_diff (coefficient_diff ha hb hp hn hd hm hB hr hA) hk j
  have hx := (h.coeff ha hp hc).padded (min_le_left _ _) j
  have hy := (h'.coeff hb hp hc).padded (min_le_left _ _) j
  have hpos := lowerGap_pos hp hc
  have hu := he.inverses hk (hx.inverse hpos) (hy.inverse hpos)
    (hx.inv_bound hpos) (hy.inv_bound hpos) (by positivity)
  have hv := (hu.left (keep_bound j) zero_le_one).right (keep_bound j) (by positivity)
  simpa only [one_mul,mul_one,invModulus,minorInv,invBudget] using hv


def rowModulus (η M U J : ℝ) :=
  let K := 1/η^2
  let L := productConstant (K*M) U (K^2*M) J
  2*K^2 + 2*productConstant (K*M*U) (M*K) L (M*K^2)

theorem rowModulus_nonneg {U J : ℝ} (η : ℝ) (hm : 0 ≤ M) (hu : 0 ≤ U) (hj : 0 ≤ J) :
    0 ≤ rowModulus η M U J := by
  simp only [rowModulus,productConstant]
  positivity

omit [DecidableEq κ] in
theorem row_diff {U J : ℝ} {Y Y' : Matrix κ κ ℝ}
    (ha : Admissible n η B r) (hb : Admissible n η B' r')
    (hp : 0 < η) (hr : Near r r' δ) (hm : 0 ≤ M) (hA : Bound A M)
    (hu : 0 ≤ U) (hj : 0 ≤ J) (hy : Bound Y U) (hy' : Bound Y' U)
    (hd : OpDiff Y Y' δ J) :
    OpDiff (rowResolvent A (penalty ∘ r) Y) (rowResolvent A (penalty ∘ r') Y') δ
      (rowModulus η M U J) := by
  have he := penalty_diff ha hb hp hr
  have hl := (ha.penalty_bound hp).mul hA (by positivity)
  have hv := (he.right hA (by positivity)).mul hd hl hy' (by positivity) (by positivity)
  have ht := hA.transpose hm
  exact he.sub (hv.mul (he.left ht hm) (hl.mul hy (by positivity))
    (ht.mul (hb.penalty_bound hp) hm) (by positivity)
    (by unfold productConstant; positivity))

def dropModulus (η c M : ℝ) :=
  rowModulus η M (invBudget η c) (invModulus η c M)

theorem dropModulus_nonneg (η c : ℝ) (hm : 0 ≤ M) :
    0 ≤ dropModulus η c M := rowModulus_nonneg _ hm
  (by unfold invBudget; positivity) (invModulus_nonneg _ _ hm)

theorem Gaps.drop_diff (h : Gaps A n c B r) (h' : Gaps A n c B' r')
    (ha : Admissible n η B r) (hb : Admissible n η B' r')
    (hp : 0 < η) (hc : 0 < c) (hn : 0 < n) (hd : 0 ≤ δ)
    (hm : (Fintype.card ι : ℝ)/n ≤ M) (hB : Near B B' δ) (hr : Near r r' δ)
    (hA : Bound A M) (j : κ) :
    OpDiff (dropCol A n B r j) (dropCol A n B' r' j) δ (dropModulus η c M) := by
  have hm' : 0 ≤ M := (by positivity : 0 ≤ (Fintype.card ι : ℝ)/n).trans hm
  have he := minor_diff h.full h'.full ha hb hp hc hn hd hm hB hr hA j
  exact row_diff ha hb hp hr hm' hA (by unfold invBudget; positivity)
    (invModulus_nonneg _ _ hm') (h.full.minor_bound ha hp hc j)
    (h'.full.minor_bound hb hp hc j) he

end RegularCapacity.Spectral
end
