import RegularCapacity.Poincare.Line

/-!
# Normal integration on compact intervals and the signed primitive of a square
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Poincare

open MeasureTheory Filter Topology Set
open ProbabilityTheory
open Smoothing (normal energy)
open scoped Real
variable {f d : ℝ → ℝ} {a b r s : ℝ}

def pdf := gaussianPDFReal 0 1

theorem pos (x : ℝ) : 0 < pdf x := gaussianPDFReal_pos _ _ x one_ne_zero

theorem pdf_deriv (x : ℝ) : deriv pdf x = -x * pdf x := by
  have h := ((((hasDerivAt_id' x).pow 2).neg.div_const 2).exp.const_mul ((√(2 * Real.pi))⁻¹))
  simp only [Pi.neg_apply,Pi.pow_apply] at h
  rw [show pdf = (fun x : ℝ => (√(2*Real.pi))⁻¹ * Real.exp (-(x^2)/2)) from by
    funext y; simp [pdf,gaussianPDFReal],h.deriv]
  norm_num
  ring

theorem smooth : ContDiff ℝ 1 pdf := by
  unfold pdf gaussianPDFReal
  fun_prop

theorem pdf_int (h : Integrable f normal) : Integrable (fun x => pdf x*f x) volume := by
  rw [Smoothing.normal,gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (Eventually.of_forall fun _ => gaussianPDF_lt_top)] at h
  simpa only [toReal_gaussianPDF,smul_eq_mul,pdf] using h

theorem density (f : ℝ → ℝ) : (∫ x, f x ∂normal) = ∫ x, pdf x*f x :=
  integral_gaussianReal_eq_integral_smul one_ne_zero

theorem local_int (h : Integrable f normal) (a b : ℝ) :
    IntervalIntegrable f volume a b := by
  have he : (fun x => pdf x*f x*Sobolev.invPdf x) = f := by
    funext x
    rw [mul_right_comm]
    change pdf x * (pdf x)⁻¹ * f x = _
    rw [mul_inv_cancel₀ (pos x).ne',one_mul]
  have hi : IntegrableOn f (uIcc a b) := by
    have hz := ((pdf_int h).integrableOn (s := uIcc a b)).mul_continuousOn
      Sobolev.inv_cont.continuousOn isCompact_uIcc
    rwa [he] at hz
  exact (intervalIntegrable_iff.mpr (hi.mono_set uIoc_subset_uIcc))

def mass (d : ℝ → ℝ) (x : ℝ) := ∫ z in (0:ℝ)..x, d z ^ 2

theorem mass_nonneg (d : ℝ → ℝ) (ha : 0 ≤ a) : 0 ≤ mass d a :=
  intervalIntegral.integral_nonneg ha (fun _ _ => sq_nonneg _)

theorem mass_nonpos (d : ℝ → ℝ) (ha : a ≤ 0) : mass d a ≤ 0 := by
  rw [mass,intervalIntegral.integral_symm]
  exact neg_nonpos.mpr (intervalIntegral.integral_nonneg ha (fun _ _ => sq_nonneg _))

theorem local_sq (h : MemLp d 2 normal) (a b : ℝ) :
    IntervalIntegrable (fun z => d z ^ 2) volume a b :=
  local_int ((memLp_two_iff_integrable_sq h.aestronglyMeasurable).mp h) a b

theorem mass_cont (h : MemLp d 2 normal) : Continuous (mass d) :=
  intervalIntegral.continuous_primitive (local_sq h) 0

end RegularCapacity.Poincare
end
