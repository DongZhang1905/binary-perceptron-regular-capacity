import RegularCapacity.Spline.Scale

/-!
# Error caused by smoothing a fixed vector program
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Probe

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Readout Replacement Empirical Variation Guard Obstruction Spline
open Extension (Region gap_sum length_mat gap_scale gap_relu)
open scoped Real
variable {p q k n : ℕ} {s : Side} {P : Code k s}
  {K M J L B δ γ ε t : ℝ} {e : Tape k p q} {A : Mat p q}

theorem single_bias (hδ : 0 < δ) (x : Vec n) :
    gap (soft δ ∘ x) (relu x) ≤ δ*√(n:ℝ) := by
  have h : energy ((soft δ ∘ x) - relu x) ≤ energy (fun _ : Fin n => δ) :=
    Finset.sum_le_sum fun i _ => sq_le_sq.mpr ((soft_close hδ _).trans (le_abs_self _))
  exact (Real.sqrt_le_sqrt h).trans_eq (by
    rw [energy_repeat,Real.sqrt_mul (by positivity),Real.sqrt_sq hδ.le,mul_comm])

theorem matrix_bias {x y : Vec q} (hk : 0 ≤ K) (ha : Bound A K)
    (h : gap x y ≤ L*t) : gap (A *ᵥ x) (A *ᵥ y) ≤ √K*L*t := by
  rw [gap,← mulVec_sub,mul_assoc]
  exact (bounded ha hk _).trans (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _))

theorem dimension (hr : Region K M e A) (hm : 1 ≤ M) (s : Side) :
    √(dim p q s:ℝ) ≤ M*√(q:ℝ) := by
  cases s
  · exact hr.aspect
  · exact le_mul_of_one_le_left (Real.sqrt_nonneg _) hm

theorem dim_sq (hr : Region K M e A) (hm : 1 ≤ M) (s : Side) :
    (dim p q s:ℝ) ≤ M^2*q := by
  simpa only [Real.sq_sqrt (Nat.cast_nonneg _),mul_pow] using
    pow_le_pow_left₀ (Real.sqrt_nonneg _) (dimension hr hm s) 2

def Bias (P : Code k s) (K M L : ℝ) :=
  ∀ {p q} {e : Tape k p q} {A : Mat p q} {δ : ℝ}, Region K M e A → 0 < δ →
    gap (compute (soft δ) e A P) (Readout.eval e A P) ≤ L*(δ*√(q:ℝ))

theorem bias (P : Code k s) (hk : 0 ≤ K) (hm : 1 ≤ M) : ∃ L, 0 ≤ L ∧ Bias P K M L := by
  have hm' := zero_le_one.trans hm
  induction P with
  | one | aux =>
    refine ⟨0,le_rfl,?_⟩
    intro p q e A δ _ _
    simp [compute,Readout.eval,gap,length,energy]
  | add _ _ hf hg =>
    obtain ⟨L,hl,hf⟩ := hf
    obtain ⟨J,hj,hg⟩ := hg
    refine ⟨L+J,add_nonneg hl hj,?_⟩
    intro p q e A δ hr hd
    rw [add_mul,compute,Readout.eval]
    exact (gap_sum _ _ _ _).trans (add_le_add (hf hr hd) (hg hr hd))
  | scale r _ hf =>
    obtain ⟨L,hl,hf⟩ := hf
    refine ⟨|(r:ℝ)| *L,by positivity,?_⟩
    intro p q e A δ hr hd
    rw [compute,Readout.eval,gap_scale,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hf hr hd) (abs_nonneg _)
  | @pos s P hf =>
    obtain ⟨L,hl,hf⟩ := hf
    refine ⟨M+L,by positivity,?_⟩
    intro p q e A δ hr hd
    rw [compute,Readout.eval,add_mul]
    refine (triangle _ (relu (compute (soft δ) e A P)) _).trans
      (add_le_add ((single_bias hd _).trans ?_) ((gap_relu _ _).trans (hf hr hd)))
    rw [mul_left_comm M]
    exact mul_le_mul_of_nonneg_left (dimension hr hm s) hd.le
  | mul _ hf =>
    obtain ⟨L,hl,hf⟩ := hf
    exact ⟨√K*L,by positivity,fun hr hd => matrix_bias hk hr.op (hf hr hd)⟩
  | trans _ hf =>
    obtain ⟨L,hl,hf⟩ := hf
    exact ⟨√K*L,by positivity,fun hr hd => matrix_bias hk (hr.op.transpose hk) (hf hr hd)⟩

end RegularCapacity.Probe
end

/-!
# A continuous bounded observable for the exact program's loss
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Probe

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Readout Replacement Empirical Variation Guard Obstruction Spline
open Extension (Region gap_sum length_mat gap_scale gap_relu)
open scoped Real
variable {p q k n : ℕ} {s : Side} {P : Code k s}
  {K M J L B δ γ ε t : ℝ} {e : Tape k p q} {A : Mat p q}

theorem Bias.energy (h : Bias P K M L) (hl : 0 ≤ L) {D : ℝ}
    (he : Extension.Estimate P K M J D) (hr : Region K M e A) (hd : 0 < δ) (hu : δ ≤ 1) :
    Spectral.energy (compute (soft δ) e A P) ≤ (L+J)^2*q := by
  have ht := (near_length _ _).trans (add_le_add (h hr hd) (he.size hr))
  have hm : length (compute (soft δ) e A P) ≤ (L+J)*√(q:ℝ) := by
    rw [add_mul]
    refine ht.trans (add_le_add ?_ le_rfl)
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (Real.sqrt_nonneg _) hu) hl
  simpa only [length_sq,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)] using
    pow_le_pow_left₀ (length_nonneg _) hm 2

theorem Bias.gap (h : Bias P K M L) (hr : Region K M e A) (hd : 0 < δ) (hq : 0 < q) :
    |rms q (compute (soft δ) e A P) - rms q (Readout.eval e A P)| ≤ L*δ := by
  have hh := h hr hd
  rw [rms,rms,← sub_div,abs_div,abs_of_nonneg (Real.sqrt_nonneg _),
    div_le_iff₀ (by positivity),abs_le,mul_assoc]
  have h₁ := near_length (compute (soft δ) e A P) (Readout.eval e A P)
  have h₂ := near_length (Readout.eval e A P) (compute (soft δ) e A P)
  rw [gap_comm] at h₂
  constructor <;> linarith only [h₁,h₂,hh]

def score (P : Code k s) (δ γ : ℝ) (e : Tape k p q) (A : Mat p q) : ℝ :=
  test γ (energy (compute (soft δ) e A P) / q)

theorem score_mem (P : Code k s) (δ γ : ℝ) (e : Tape k p q) (A : Mat p q) :
    score P δ γ e A ∈ Icc (0:ℝ) 1 := test_mem _ _

theorem score_eq (P : Code k s) (δ γ : ℝ) (e : Tape k p q) (A : Mat p q) :
    score P δ γ e A = test γ ((rms q (compute (soft δ) e A P))^2) := by
  rw [score,rms_sq (Nat.cast_nonneg _),av,energy_dot]

theorem compute_cont (P : Code k s) (δ : ℝ) (e : Tape k p q) :
    Continuous (fun A : Mat p q => compute (soft δ) e A P) := by
  induction P with
  | one | aux => exact continuous_const
  | add _ _ hf hg => exact hf.add hg
  | scale r _ hf => exact hf.const_smul (r:ℝ)
  | pos _ hf =>
    simp only [compute]
    exact continuous_pi fun i => (soft_cont _).comp ((continuous_apply i).comp hf)
  | mul _ hf => exact continuous_id.matrix_mulVec hf
  | trans _ hf => exact continuous_id.matrix_transpose.matrix_mulVec hf

theorem score_cont (P : Code k s) (δ γ : ℝ) (e : Tape k p q) :
    Continuous (score P δ γ e) := by
  have ht := compute_cont P δ e
  unfold score energy
  apply (test_cont _).comp
  fun_prop

end RegularCapacity.Probe
end
