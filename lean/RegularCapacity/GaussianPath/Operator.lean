import RegularCapacity.GaussianPath.FieldWeight
import RegularCapacity.Spectral.RowNorm
import RegularCapacity.Step.Predict

/-!
# Uniform integrability estimates for the squared design norm
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open ProbabilityTheory Obstruction Matrix Spectral
open scoped Real
universe u
variable (e : Experiment.{u}) {s t : ℝ}
open Step
variable {R B : ℝ}

def cut (R : ℝ) := 8*(2*R*Real.log 17 + 1)

theorem cut_pos (hR : 1 ≤ R) : 0 < cut R := by
  have := zero_lt_one.trans_le hR
  have := Gaussian.log17
  unfold cut
  positivity

theorem level_le (hR : 1 ≤ R) (k : ℕ) :
    Gaussian.level R 1 (k+1) ≤ cut R * (k+1) := by
  have hr := zero_lt_one.trans_le hR
  have hi := Gaussian.log17
  rw [Gaussian.level,Gaussian.cutoff,NNReal.coe_one,mul_pow,Real.sq_sqrt (by positivity)]
  unfold cut
  linarith only [mul_nonneg (mul_nonneg hr.le hi.le) (Nat.cast_nonneg (α := ℝ) k)]

theorem design_risk (hs : 0 < s) (hu : s ≤ 1) (hR : 1 ≤ R) (hm : e.m ≤ R*e.n) (k : ℕ) :
    risk (law e) (fun w => Bound (Y e s w) (cut R * (k+1))) ≤ 2*Real.exp (-(k:ℝ)) := by
  have ht := cut_pos hR
  have hk : 0 ≤ cut R * (k+1) := by positivity
  have ha : Gaussian.Entries (law e) (normalized (Y e) s) e.n :=
    Motion.entries Canonical.observations e.n_pos hs
  have hi := ha.sub.operator e.n_pos (zero_lt_one.trans_le hR) zero_lt_one
    (by positivity : 0 < (k:ℝ)+1) (e.card_m.le.trans hm)
    (e.card_n.le.trans (le_mul_of_one_le_left e.n_pos.le hR)) (level_le hR k)
  have hd : risk (law e) (fun w => Bound (Y e s w) (cut R * (k+1))) ≤
      Gaussian.tail (k+1) e.n := by
    refine risk_transfer hi (fun w hw => ?_)
    have hb := hw.smul √s
    rw [normalized,← mul_smul,mul_inv_cancel₀ (Real.sqrt_pos.2 hs).ne',one_smul,
      Real.sq_sqrt hs.le] at hb
    exact hb.mono (mul_le_of_le_one_left hk hu)
  have hn : 1 ≤ e.n := by
    rw [Experiment.n]
    exact_mod_cast e.cols_pos
  refine hd.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
  exact neg_le_neg ((le_add_of_nonneg_right zero_le_one).trans
    (le_mul_of_one_le_right (by positivity) hn))

theorem row_operator (hu : s < 1) (w : Sample e) (hR : 1 ≤ R) (k : ℕ)
    (hA : Bound (Y e s w) (cut R * (k+1))) :
    Bound (Y e s w * V e w s + noiseMatrix e.n (output e s w))ᵀ
      (2 * (e.L^2 * cut R + 1) * (k+1)) := by
  have h := bounded_vector (bounded e s w)
  rw [e.card_n,one_pow,mul_one] at h
  have := cut_pos hR
  exact (Spectral.row_bound e.n_pos h hA (by positivity) (slope_control e hu w)).mono
    (by linarith only [Nat.cast_nonneg (α := ℝ) k])

end RegularCapacity.GaussianPath
end

/-!
# Variance bounds for adaptive row and column tests
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open ProbabilityTheory Obstruction Matrix Spectral
open scoped Real
universe u
variable (e : Experiment.{u}) {s t : ℝ}
open Step
variable {R B : ℝ}

def columnRate (B : ℝ) := e.L^2 * (e.n * B^2)
def rowRate (R B : ℝ) := 2*(e.L^2*cut R + 1)*(e.m * (B^2+1))*tailSum

theorem column_test (ht : t < 1) {x : Fin e.cols → Sample e → ℝ}
    (hb : ∀ j w, ‖x j w‖ ≤ B) (w : Sample e) :
    transformPower (U e) x t w ≤ columnRate e B := by
  let y := fun j => x j w
  have he : transformPower (U e) x t w = energy ((V e w t)ᵀ *ᵥ y) := by
    simp only [transformPower,U,energy,mulVec,dotProduct,transpose_apply,y,mul_comm]
  rw [he]
  have hh := bounded_vector (x := y) (fun j => hb j w)
  rw [e.card_n] at hh
  exact (slope_control e ht w y).trans (mul_le_mul_of_nonneg_left hh (sq_nonneg _))

theorem row_test (ht : t < 1) {x : Fin e.rows → Sample e → ℝ}
    (hR : 1 ≤ R) (hb : ∀ i w, ‖x i w‖ ≤ B) (w : Sample e) (k : ℕ)
    (ha : Bound (Y e t w) (cut R * (k+1))) :
    transformPower (rowKernel e) x t w ≤
      2*(e.L^2*cut R + 1)*(e.m * (B^2+1))*((k:ℝ)+1) := by
  let y := fun i => x i w
  have he : transformPower (rowKernel e) x t w =
      energy ((Y e t w * V e w t + noiseMatrix e.n (output e t w))ᵀ *ᵥ y) := by
    simp only [transformPower,rowKernel,energy,mulVec,dotProduct,transpose_apply,y,mul_comm]
  rw [he,mul_right_comm _ (e.m * (B^2+1))]
  have hh := bounded_vector (x := y) (fun i => hb i w)
  rw [e.card_m] at hh
  have := cut_pos hR
  exact (row_operator e ht w hR k ha y).trans
    (mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right zero_le_one) e.m_pos.le)) (by positivity))

theorem row_expect (hs : 0 < s) (hu : s < 1) (hR : 1 ≤ R) (hm : e.m ≤ R*e.n)
    {x : Fin e.rows → Sample e → ℝ} (hb : ∀ i w, ‖x i w‖ ≤ B) :
    (∫ w, transformPower (rowKernel e) x s w ∂law e) ≤ rowRate e R B := by
  have := e.m_pos
  have := cut_pos hR
  refine mean_level (by positivity) (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_
  intro k
  exact risk_transfer (design_risk e hs hu.le hR hm k) (fun w ha => row_test e hu hR hb w k ha)

theorem column_weighted (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1) (hu : s < 1)
    {x : Fin e.cols → Sample e → ℝ} (hx : ∀ j, StronglyMeasurable[info e s] (x j))
    (hb : ∀ j w, ‖x j w‖ ≤ B) :
    second (law e) (∑ j, x j * (X e j t-X e j s)) ≤ (t-s)*columnRate e B := by
  rw [transformed_isometry hs ht hr hu (fun j => output_integral e j hs ht hr hu) hx hb]
  refine (integral_mono_of_nonneg (.of_forall fun _ => integral_nonneg fun _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _) (integrableOn_const (C := columnRate e B)
      measure_Ioo_lt_top.ne) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    exact (integral_mono_of_nonneg (.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (integrable_const (columnRate e B)) (.of_forall (column_test e (hv.2.trans_le hr) hb))).trans
        (by simp)
  rw [setIntegral_const,Real.volume_real_Ioo,max_eq_left (sub_nonneg.2 ht),smul_eq_mul]

theorem row_weighted (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1) (hu : s < 1)
    (hR : 1 ≤ R) (hm : e.m ≤ R*e.n)
    {x : Fin e.rows → Sample e → ℝ} (hx : ∀ i, StronglyMeasurable[info e s] (x i))
    (hb : ∀ i w, ‖x i w‖ ≤ B) :
    second (law e) (∑ i, x i * rowMartingale e i s t) ≤ (t-s)*rowRate e R B := by
  rw [transformed_isometry hs ht hr hu (fun i => row_integral e i hs ht hr hu) hx hb]
  refine (integral_mono_of_nonneg (.of_forall fun _ => integral_nonneg fun _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _) (integrableOn_const (C := rowRate e R B)
      measure_Ioo_lt_top.ne) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    exact row_expect e (hs.trans_lt hv.1) (hv.2.trans_le hr) hR hm hb
  rw [setIntegral_const,Real.volume_real_Ioo,max_eq_left (sub_nonneg.2 ht),smul_eq_mul]

end RegularCapacity.GaussianPath
end
