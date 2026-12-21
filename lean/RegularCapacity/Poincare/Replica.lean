import RegularCapacity.Poincare.Slice
import RegularCapacity.Start.Replica
import RegularCapacity.Bridge.Product
import RegularCapacity.Polarization.Product

/-!
# Variance loss under an independent Gaussian perturbation
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Poincare

open MeasureTheory Filter Topology Set
open ProbabilityTheory
open Smoothing (normal energy)
open scoped Real
variable {f d : ℝ → ℝ} {a b r s : ℝ}
open Start

theorem fibres (he : a^2+b^2 = 1) (hm : Measurable f) (hf : MemLp f 2 normal) :
    ∀ᵐ x ∂normal, MemLp (fun y => f (a*x+b*y)) 2 normal := by
  filter_upwards [(hf.comp_measurePreserving (combination_law he)).integrable_sq.prod_right_ae]
    with x hx
  exact (memLp_two_iff_integrable_sq
    (hm.comp (measurable_const.add (measurable_const.mul measurable_id))).aestronglyMeasurable).2 hx

theorem mean_mem (he : a^2+b^2 = 1) (hm : Measurable f) (hf : MemLp f 2 normal) :
    MemLp (average a b f) 2 normal := by
  have hm' : Measurable (average a b f) :=
    Bridge.meas_marginal normal (hm.comp (combination_law he).measurable)
  refine (memLp_two_iff_integrable_sq hm'.aestronglyMeasurable).2
    ((hf.comp_measurePreserving (combination_law he)).integrable_sq.integral_prod_left.mono_nonneg
      (hm'.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun _ => sq_nonneg _) ?_)
  filter_upwards [fibres he hm hf] with x hx
  exact sub_nonneg.mp ((variance_eq_sub hx) ▸ variance_nonneg _ _)

theorem total (he : a^2+b^2 = 1) (hf : MemLp f 2 normal) :
    (∫ x, ∫ y, (f (a*x+b*y))^2 ∂normal ∂normal) = energy f := by
  rw [energy,← Polarization.pull (combination_law he) hf.integrable_sq.aestronglyMeasurable]
  exact (integral_prod _ (hf.comp_measurePreserving (combination_law he)).integrable_sq).symm

def error (a b : ℝ) (f : ℝ → ℝ) (z : ℝ × ℝ) :=
  (f (combination a b z) - average a b f z.1)^2

theorem error_mem (he : a^2+b^2 = 1) (hm : Measurable f) (hf : MemLp f 2 normal) :
    Integrable (error a b f) (normal.prod normal) :=
  ((hf.comp_measurePreserving (combination_law he)).sub
    ((mean_mem he hm hf).comp_measurePreserving measurePreserving_fst)).integrable_sq

theorem loss (he : a^2+b^2 = 1) (hm : Measurable f) (hf : MemLp f 2 normal) :
    (∫ z, error a b f z ∂normal.prod normal) = energy f - energy (average a b f) := by
  rw [integral_prod _ (error_mem he hm hf),← total he hf,energy]
  refine Eq.trans ?_ (integral_sub (hf.comp_measurePreserving (combination_law he)).integrable_sq.integral_prod_left
      (mean_mem he hm hf).integrable_sq)
  refine integral_congr_ae ?_
  filter_upwards [fibres he hm hf] with x hx
  exact (variance_eq_integral hx.aemeasurable).symm.trans (variance_eq_sub hx)

end RegularCapacity.Poincare
end
