import RegularCapacity.Heat.Normal

/-!
# Convolution preserves the Lipschitz bound and varies continuously with noise scale
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Heat

open MeasureTheory Filter Topology Set
open ProbabilityTheory
open scoped Real
variable {t x y d L z u : ℝ} {f : ℝ → ℝ}
open Smoothing (normal)

theorem normal_affine (x y : ℝ) :
    Integrable (fun g : ℝ => x+y*g) normal :=
  (integrable_const x).add (Smoothing.first.const_mul y)

theorem integrable_normal (hf : LipschitzWith 1 f) (x y : ℝ) :
    Integrable (fun g => f (x+y*g)) normal := by
  have hm := hf.continuous.measurable
  refine ((integrable_const ‖f 0‖).add (normal_affine x y).norm).mono'
    ((hm.comp (measurable_const.add (measurable_const.mul measurable_id))).aestronglyMeasurable) (Eventually.of_forall fun g => ?_)
  have h := hf.dist_le_mul (x+y*g) 0
  rw [dist_eq_norm,dist_zero_right,NNReal.coe_one,one_mul] at h
  exact (norm_le_norm_sub_add (f (x+y*g)) (f 0)).trans (by simp only [Pi.add_apply]; linarith)

theorem contraction (hf : LipschitzWith 1 f) (ht : 0 < t) : LipschitzWith 1 (conv k f t) := by
  apply lipschitzWith_iff_dist_le_mul.2
  intro x y
  rw [normal_eq hf.continuous.measurable ht x,normal_eq hf.continuous.measurable ht y,
    dist_eq_norm,← integral_sub (integrable_normal hf x _) (integrable_normal hf y _),
    NNReal.coe_one,one_mul]
  refine (norm_integral_le_integral_norm _).trans ?_
  have h := (integrable_normal hf x √t).sub (integrable_normal hf y √t)
  refine (integral_mono h.norm (integrable_const (dist x y)) fun g => ?_).trans (by simp)
  simpa only [Pi.sub_apply,dist_add_right,NNReal.coe_one,one_mul,← dist_eq_norm] using
    (hf.dist_le_mul (x+√t*g) (y+√t*g))

theorem gradient_bound (hf : LipschitzWith 1 f) (ht : 0 < t) (x : ℝ) :
    |conv kx f t x| ≤ 1 := by
  simpa using (first (of_lipschitz hf) ht x).le_of_lipschitz (contraction hf ht)

theorem scale_change (hf : LipschitzWith 1 f) (ht : 0 < t) (hu : 0 < u) (x : ℝ) :
    |conv k f t x-conv k f u x| ≤ |√t-√u| * ∫ g, |g| ∂normal := by
  rw [normal_eq hf.continuous.measurable ht x,normal_eq hf.continuous.measurable hu x,
    ← integral_sub (integrable_normal hf x _) (integrable_normal hf x _),← Real.norm_eq_abs,
    ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono
    ((integrable_normal hf x √t).sub (integrable_normal hf x √u)).norm
    (Smoothing.first.abs.const_mul _) (fun g => ?_))
  simpa only [Real.dist_eq,add_sub_add_left_eq_sub,← sub_mul,abs_mul,NNReal.coe_one,one_mul,
    Real.norm_eq_abs,id_eq] using hf.dist_le_mul (x+√t*g) (x+√u*g)

end RegularCapacity.Heat
end
