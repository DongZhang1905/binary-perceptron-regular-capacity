import RegularCapacity.Static.Mean

/-!
# A uniform covariance error bound from the fixed second moment
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Static

open MeasureTheory Filter Topology Set
open Columns
open Smoothing (normal)
variable {M N : Columns.Law} {a b t : ℝ}

def trunc (a : ℝ) (p : Triple) := cut (-a) a p.1.2*cut (-1) 1 p.2

theorem trunc_cont (a : ℝ) : Continuous (trunc a) :=
  ((cut_cont _ _).comp continuous_fst.snd).mul ((cut_cont _ _).comp continuous_snd)

theorem trunc_bound (ha : 0 < a) (p : Triple) : ‖trunc a p‖ ≤ a := by
  rw [trunc,Real.norm_eq_abs,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 (cut_range (by norm_num) _))).trans
    (abs_le.2 (cut_range (by linarith) _))

theorem cut_error (ha : 0 < a) (x : ℝ) : |x-cut (-a) a x| ≤ a⁻¹*x^2 := by
  rw [← div_eq_inv_mul,le_div_iff₀ ha]
  rcases lt_trichotomy x (-a) with h|rfl|h
  · simp only [cut,min_eq_right (show x ≤ a by linarith),max_eq_left h.le,
      abs_of_nonpos (show x- -a ≤ 0 by linarith)]
    nlinarith [sq_nonneg (x+a)]
  · rw [cut_eq (show -a ∈ Icc (-a) a from ⟨le_rfl,by linarith⟩)]
    simp [sq_nonneg]
  rcases le_or_gt x a with hx|hx
  · rw [cut_eq (show x ∈ Icc (-a) a from ⟨h.le,hx⟩)]
    simp [sq_nonneg]
  rw [cut,min_eq_left hx.le,max_eq_right (by linarith : -a ≤ a),
    abs_of_nonneg (sub_nonneg.mpr hx.le)]
  nlinarith [sq_nonneg (x-a)]

theorem estimate (q : Plan M) (ha : 0 < a) :
    |cov q-(∫ p, trunc a p ∂μ q)| ≤ a⁻¹ := by
  have hi : Integrable (trunc a) (μ q) :=
    (integrable_const a).mono' (trunc_cont a).measurable.aestronglyMeasurable
      (Eventually.of_forall (trunc_bound ha))
  have hj : Integrable (fun p => p.1.2^2) (μ q) :=
    (G q).integrable_comp_of_integrable Smoothing.square.integrable_sq
  have he : (∫ p, p.1.2^2 ∂μ q) = 1 :=
    (pull (G q) (f := fun g => g^2) (by fun_prop)).trans Smoothing.second
  rw [cov,← integral_sub (cov_integrable q) hi,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae
    ((cov_integrable q).sub hi).norm (hj.const_mul a⁻¹) ?_).trans (by rw [integral_const_mul,he,mul_one]))
  filter_upwards [support q] with p hp
  simp only [Pi.sub_apply,Real.norm_eq_abs,trunc,cut_eq hp,← sub_mul,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 hp)).trans (cut_error ha _)

end RegularCapacity.Static
end
