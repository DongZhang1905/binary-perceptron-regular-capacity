import RegularCapacity.Initialization.Row

/-!
# Matching column coefficients

In an ordinary real inner product space, J is the rotated Gaussian driver.
The assumptions below specify the unscaled martingale moments, the covariance
of the coupling, and orthogonality of the regression error. The target
cross-correlations with the normalized increments follow from these inputs.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Initialization

open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {p w g : ℕ → ℝ} {n : ℕ} {δ : ℝ} {C Z X : ℕ → E}

def rho (p w g : ℕ → ℝ) (i : ℕ) := coeff p w i / g i

theorem rotation (p : ℕ → ℝ) {i : ℕ}
    (hg : Real.sqrt (w i) ≤ g i) :
    rho p w g i ∈ Set.Icc (0 : ℝ) 1 ∧ rho p w g i * g i = coeff p w i := by
  have hb : coeff p w i ≤ g i := (Real.sqrt_le_sqrt (min_le_left _ _)).trans hg
  have hp : 0 ≤ coeff p w i := Real.sqrt_nonneg _
  unfold rho
  rcases (hp.trans hb).eq_or_lt with hz|hz
  · have he := le_antisymm (hb.trans hz.ge) hp
    rw [he,zero_div,zero_mul]
    exact ⟨⟨le_rfl,zero_le_one⟩,rfl⟩
  · exact ⟨⟨div_nonneg hp hz.le,(div_le_one hz).mpr hb⟩,div_mul_cancel₀ _ hz.ne'⟩

def driver (p w g : ℕ → ℝ) (C Z : ℕ → E) (i : ℕ) :=
  rho p w g i • C i + Real.sqrt (1 - rho p w g i ^ 2) • Z i

theorem driver_unit (p : ℕ → ℝ) {i : ℕ}
    (hg : Real.sqrt (w i) ≤ g i) (hc : ⟪C i,C i⟫_ℝ = 1)
    (hz : ⟪Z i,Z i⟫_ℝ = 1) (hzc : ⟪Z i,C i⟫_ℝ = 0) :
    ⟪driver p w g C Z i,driver p w g C Z i⟫_ℝ = 1 := by
  obtain ⟨⟨hl,hu⟩,_⟩ := rotation p hg
  have hs : rho p w g i ^ 2 ≤ 1 := by nlinarith
  simpa only [mix,div_one,driver] using mix_unit hs hc hz hzc

def increment (δ : ℝ) (X : ℕ → E) (j : ℕ) :=
  (Real.sqrt δ)⁻¹ • (X (j+1) - X j)

theorem increment_sum (hδ : 0 < δ) (h0 : X 0 = 0) (n : ℕ) :
    ∑ i ∈ Finset.range n, Real.sqrt δ • increment δ X i = X n := by
  simp only [increment,smul_smul,mul_inv_cancel₀ (Real.sqrt_pos_of_pos hδ).ne',one_smul]
  rw [Finset.sum_range_sub,h0,sub_zero]

theorem increment_gram (hδ : 0 < δ)
    (hm : ∀ i j, i ≤ j → j ≤ n → ⟪X j,X i⟫_ℝ = (i : ℝ)*δ) :
    Orthonormal ℝ (fun i : Fin n => increment δ X i.val) := by
  have off : ∀ i j : Fin n, i < j → ⟪increment δ X j.val,increment δ X i.val⟫_ℝ = 0 := by
    intro i j hij
    have hi : i.val < j.val := hij
    simp only [increment,real_inner_smul_left,real_inner_smul_right,inner_sub_left,inner_sub_right]
    rw [hm _ _ (Nat.succ_le_succ hi.le) j.isLt,hm _ _ (by omega) j.isLt,
      hm _ _ hi j.isLt.le,hm _ _ hi.le j.isLt.le]
    ring
  apply orthonormal_iff_ite.mpr
  intro i j
  rcases lt_trichotomy i j with hij|rfl|hij
  · rw [real_inner_comm, off i j hij, ite_eq_right hij.ne]
  · rw [ite_eq_left rfl,increment,real_inner_smul_left,real_inner_smul_right,
      real_inner_self_eq_norm_sq,norm_sub_sq_real]
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq (X i.val),
      hm _ _ le_rfl i.isLt,hm _ _ (Nat.le_succ _) i.isLt,hm _ _ le_rfl i.isLt.le,
      Nat.cast_succ]
    have hn := (Real.sqrt_pos_of_pos hδ).ne'
    field_simp
    nlinarith [Real.sq_sqrt hδ.le]
  · rw [off j i hij, ite_eq_right hij.ne']


structure ColumnData (p w g : ℕ → ℝ) (C Z X : ℕ → E) (n : ℕ) (δ : ℝ) : Prop where
  start : X 0 = 0
  moments : ∀ i j, i ≤ j → j ≤ n → ⟪X j,X i⟫_ℝ = (i : ℝ)*δ
  covariance : ∀ i < n, Real.sqrt (w i) ≤ g i
  coupling : ∀ i < n, ⟪driver p w g C Z i,X (i+1)⟫_ℝ = g i
  regression : ∀ i < n, ⟪C i - rho p w g i • driver p w g C Z i,X (i+1)⟫_ℝ = 0
  fresh : ∀ i < n, ∀ j ≤ i, ⟪C i,X j⟫_ℝ = 0
  martingale : ∀ i j, i < j → j ≤ n → ⟪C i,X j⟫_ℝ = ⟪C i,X (i+1)⟫_ℝ

theorem column_initialization (hδ : 0 < δ) (h : ColumnData p w g C Z X n δ) :
    Orthonormal ℝ (fun i : Fin n => increment δ X i.val) ∧
    (∑ i ∈ Finset.range n, Real.sqrt δ • increment δ X i) = X n ∧
    ∀ i < n, ∀ j < n, ⟪C i,increment δ X j⟫_ℝ =
      if i = j then coeff p w j / Real.sqrt δ else 0 := by
  refine ⟨increment_gram hδ h.moments, increment_sum hδ h.start n, ?_⟩
  intro i hi j hj
  rw [increment,real_inner_smul_right,inner_sub_right]
  rcases lt_trichotomy i j with hij|rfl|hij
  · rw [h.martingale i (j+1) (by omega) hj,h.martingale i j hij hj.le,
      sub_self,mul_zero,ite_eq_right hij.ne]
  · have hr := h.regression i hi
    rw [inner_sub_left,real_inner_smul_left,h.coupling i hi,
      (rotation p (h.covariance i hi)).2] at hr
    rw [sub_eq_zero.mp hr,h.fresh i hi i le_rfl,sub_zero,ite_eq_left rfl,div_eq_mul_inv,mul_comm]
  · rw [h.fresh i hi (j+1) hij,h.fresh i hi j hij.le, sub_self,mul_zero,ite_eq_right hij.ne']

end RegularCapacity.Initialization
end
