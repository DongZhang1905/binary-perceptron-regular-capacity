import RegularCapacity.Spectral.JointRisk

/-!
# Stability with respect to the observed matrix

This step moves the joint inequality itself from a time mesh to all
times. The matrix perturbation is measured in squared operator norm.
No resolvent needs to be recomputed between mesh points.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Spectral

open Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable [DecidableEq ι] [DecidableEq κ]

open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem act_sub (A B : Matrix ι κ ℝ) (v : κ → H) : act (A-B) v = act A v - act B v := by
  funext i
  simp [act,sub_smul,Finset.sum_sub_distrib]

theorem Gap.factor {F : Matrix κ κ ℝ} (hs : Fᵀ = F) (hg : Gap F 0) :
    ∃ W : Matrix κ κ ℝ, F = Wᵀ*W := by
  let s : Spectrum F := spectral (by rw [Matrix.IsHermitian,
    conjTranspose_eq_transpose_of_trivial,hs])
  obtain ⟨W,hw⟩ := s.apply_factor (hg.eigenvalues s)
  exact ⟨W,s.apply_self.symm.trans hw⟩

omit [DecidableEq ι] in
theorem Bound.act_le {A : Matrix ι κ ℝ} {K : ℝ} (h : Bound A K) (v : κ → H) :
    pair (act A v) (act A v) ≤ K * pair v v := by
  let D : Matrix κ κ ℝ := diagonal (fun _ => K)
  have hs : (D-Aᵀ*A)ᵀ = D-Aᵀ*A := by
    rw [transpose_sub,transpose_mul,transpose_transpose,diagonal_transpose]
  have hg : Gap (D-Aᵀ*A) 0 := by
    intro x
    have hd : x ⬝ᵥ D *ᵥ x = K*energy x := by
      rw [show D = diagonal _ from rfl,diagonal_dot]
      simp only [moment,energy,Finset.mul_sum]
    rw [sub_mulVec,dotProduct_sub,hd,← energy_mul,zero_mul]
    exact sub_nonneg.mpr (h x)
  obtain ⟨W,hw⟩ := hg.factor hs
  have he := factor_nonneg hw v
  rw [act_sub,pair_sub_right,act_mul,← act_trans,show D = diagonal _ from rfl,pair_diag,
    ← Finset.mul_sum,← pair_sq] at he
  exact sub_nonneg.mp he

omit [DecidableEq ι] [DecidableEq κ] in
theorem avg_norm_le {n : ℝ} (hn : 0 < n) (v : ι → H) :
    avg n (fun i => ‖v i‖) ≤ √((Fintype.card ι : ℝ)/n) * √(pair v v/n) := by
  have h := sq_dot_le (fun _ : ι => (1:ℝ)) (fun i => ‖v i‖)
  simp only [dotProduct,one_mul,energy,one_pow,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,mul_one,← pair_sq] at h
  apply le_of_sq_le_sq _ (by positivity)
  rw [avg,div_pow,mul_pow,Real.sq_sqrt (by positivity),
    Real.sq_sqrt (div_nonneg (pair_nonneg v) hn.le),div_mul_div_comm,← sq]
  exact div_le_div_of_nonneg_right h (sq_nonneg _)


def vectorLoss (S : ℝ) (v : H) := (max 0 (√S - ‖v‖))^2

omit [InnerProductSpace ℝ H] in
theorem vectorLoss_bound (S : ℝ) (x y : H) :
    vectorLoss S x ≤ vectorLoss S y + 2*√S*‖x-y‖ := by
  let a := max 0 (√S-‖x‖)
  let b := max 0 (√S-‖y‖)
  have ha : 0 ≤ a := le_max_left _ _
  have hb : 0 ≤ b := le_max_left _ _
  have ha' : a ≤ √S := max_le (Real.sqrt_nonneg _) (sub_le_self _ (norm_nonneg _))
  have hb' : b ≤ √S := max_le (Real.sqrt_nonneg _) (sub_le_self _ (norm_nonneg _))
  have hd : a ≤ b+‖x-y‖ := by
    refine max_le (by positivity) ?_
    have hu := norm_sub_norm_le y x
    rw [norm_sub_rev] at hu
    linarith [show √S-‖y‖ ≤ b from le_max_right _ _]
  change a^2 ≤ b^2 + _
  have he := mul_le_mul (sub_le_iff_le_add'.mpr hd)
    (show a+b ≤ 2*√S by linarith) (add_nonneg ha hb) (norm_nonneg _)
  linarith only [he]

def changeCost (L : ℝ) := 2*√(L+L)*(L*√L)

variable {n p L ρ d : ℝ} {e : ι → κ → H} {x : κ → ℝ} {v : κ → H}
variable {A A' : Matrix ι κ ℝ}

theorem PathBounds.mean_change (h : PathBounds n p L ρ e x v)
    (hd : 0 ≤ d) (ha : Bound (A-A') (d^2)) :
    avg n (fun i => ‖act (A-A') v i‖) ≤ L*√L*d := by
  have hn := h.pos
  have hl := (Real.sqrt_nonneg _).trans h.ratio
  have hv : pair v v/n ≤ L := by rw [← avg_diag]; exact h.trace
  have he := div_le_div_of_nonneg_right (ha.act_le v) hn.le
  rw [mul_div_assoc] at he
  have hu := Real.sqrt_le_sqrt (he.trans (mul_le_mul_of_nonneg_left hv (sq_nonneg _)))
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hd] at hu
  apply (avg_norm_le hn _).trans
  rw [mul_assoc,mul_comm (√L)]
  exact mul_le_mul h.ratio hu (Real.sqrt_nonneg _) hl


theorem PathBounds.joint_change (h : PathBounds n p L ρ e x v)
    (hd : 0 ≤ d) (ha : Bound (A-A') (d^2)) :
    jointGap n p A e x v ≤ jointGap n p A' e x v + changeCost L*d := by
  let S := avg n (diagEnergy v) + p * energy x
  let z := fun (F : Matrix ι κ ℝ) i => act F v i + noise e x i
  have hl := (Real.sqrt_nonneg _).trans h.ratio
  have hs : S ≤ L+L := add_le_add h.trace h.fixed
  have hb : ∀ i, vectorLoss S (z A i) ≤ vectorLoss S (z A' i) +
      2*√S * ‖act (A-A') v i‖ := by
    intro i
    have he := vectorLoss_bound S (z A i) (z A' i)
    have hx : z A i - z A' i = act (A-A') v i := by
      simp only [z,act_sub,Pi.sub_apply,add_sub_add_right_eq_sub]
    rwa [hx] at he
  have he := avg_mono h.pos.le hb
  rw [avg_add,avg_mul] at he
  have hc := mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs)
    (by norm_num : (0:ℝ) ≤ 2)) (h.mean_change hd ha)
    (avg_nonneg h.pos.le (fun _ => norm_nonneg _)) (by positivity)
  let D := energy (drift e v)/(n*(n*p))
  let W := (avg n (fun j => ‖v j‖))^2
  rw [jointGap_eq,jointGap_eq]
  change max 0 (D+avg n (fun i => vectorLoss S (z A i))-W) ≤
    max 0 (D+avg n (fun i => vectorLoss S (z A' i))-W)+changeCost L*d
  have hc' : 0 ≤ changeCost L*d := by unfold changeCost; positivity
  apply max_le (add_nonneg (le_max_left _ _) hc')
  apply le_trans _ (add_le_add_left (le_max_right _ _) _)
  unfold changeCost
  linarith only [he,hc]

theorem UniformJoint.move.{w} {ε ε' τ : ℝ} (hg : UniformJoint.{_,_,w} A' n L τ ε)
    (hd : 0 ≤ d) (ha : Bound (A-A') (d^2)) (he : ε+changeCost L*d ≤ ε') :
    UniformJoint.{_,_,w} A n L τ ε' := by
  intro E _ _ e x v p ρ hb ho
  have hx : jointGap n p A' e x v < ε := hg hb ho
  exact (hb.joint_change hd ha).trans_lt ((add_lt_add_left hx _).trans_le he)

end RegularCapacity.Spectral
end
