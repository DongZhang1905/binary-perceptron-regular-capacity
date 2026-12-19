import RegularCapacity.Sobolev.Weak

/-!
# Reading a Lebesgue primitive from weak Gaussian convergence
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Sobolev

open MeasureTheory Filter Topology Set
open Smoothing (normal energy)
open scoped Real InnerProductSpace
variable {f g : ℝ → ℝ} {a b C : ℝ}

open ProbabilityTheory

def invPdf (x : ℝ) := (gaussianPDFReal 0 1 x)⁻¹
def window (a b : ℝ) := (Ioc a b).indicator invPdf

theorem inv_cont : Continuous invPdf := by
  apply Continuous.inv₀ _ (fun x => (gaussianPDFReal_pos _ _ x one_ne_zero).ne')
  unfold gaussianPDFReal
  fun_prop

theorem window_mem (a b : ℝ) : MemLp (window a b) 2 normal := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn inv_cont.continuousOn
  refine MemLp.of_bound (inv_cont.measurable.indicator measurableSet_Ioc).aestronglyMeasurable
    (max C 0) (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Ioc a b
  · rw [window,indicator_of_mem hx]
    exact le_max_of_le_left (hC x ⟨hx.1.le,hx.2⟩)
  rw [window,indicator_of_notMem hx,norm_zero]
  exact le_max_right _ _

theorem cancel (a b : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    gaussianPDFReal 0 1 x • (f x * window a b x) = (Ioc a b).indicator f x := by
  rw [smul_eq_mul]
  by_cases hx : x ∈ Ioc a b
  · rw [window,indicator_of_mem hx,indicator_of_mem hx,invPdf,mul_left_comm,
      mul_inv_cancel₀ (gaussianPDFReal_pos _ _ _ one_ne_zero).ne',mul_one]
  simp [window,hx]

theorem pairing_window (a b : ℝ) (f : ℝ → ℝ) :
    (∫ x, f x * window a b x ∂normal) = ∫ x in Ioc a b, f x := by
  rw [Smoothing.normal,integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [cancel,integral_indicator measurableSet_Ioc]

theorem local_int (hf : MemLp f 2 normal) (a b : ℝ) : IntegrableOn f (Ioc a b) := by
  have hi := hf.integrable_mul (window_mem a b)
  rw [Smoothing.normal,gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (Eventually.of_forall fun _ => gaussianPDF_lt_top)] at hi
  simp only [Pi.mul_apply,toReal_gaussianPDF,cancel] at hi
  exact (integrable_indicator_iff measurableSet_Ioc).1 hi

theorem local_interval (hf : MemLp f 2 normal) (a b : ℝ) : IntervalIntegrable f volume a b :=
  ⟨local_int hf a b,local_int hf b a⟩

def primitive (f : ℝ → ℝ) (x : ℝ) := ∫ u in (0:ℝ)..x, f u

theorem tendsto_primitive {d : ℕ → ℝ → ℝ}
    (h : ∀ w, MemLp w 2 normal →
       Tendsto (fun n => ∫ x, d n x * w x ∂normal) atTop (𝓝 (∫ x, f x*w x ∂normal)))
    (x : ℝ) : Tendsto (fun n => primitive (d n) x) atTop (𝓝 (primitive f x)) := by
  have ht (a b : ℝ) := h _ (window_mem a b)
  simp only [pairing_window] at ht
  exact (ht 0 x).sub (ht x 0)

end RegularCapacity.Sobolev
end
