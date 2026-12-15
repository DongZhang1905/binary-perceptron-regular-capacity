import RegularCapacity.Columns.LawLimit
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.Disintegration.Integral

/-!
# Measurability of column kernels

Continuous integrals generate all the required evaluations. Approximate
the indicator of a closed half-line, then use the generating system.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Columns

open MeasureTheory Filter Topology Set
open Endpoint
open ProbabilityTheory Spectral

theorem measurable_laws {M : ℝ → Law}
    (h : ∀ f, Continuous f → Measurable fun s => (M s).eval f) :
    Measurable fun s => (M s).μ := by
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (borel_eq_generateFrom_Iic ℝ) isPiSystem_Iic
  rintro _ ⟨x,rfl⟩
  have hm : Measurable (fun s => (M s).μ.real (Iic x)) := by
    apply measurable_of_tendsto_metrizable
      (f := fun n s => (M s).eval (fun y => (thickenedIndicator (accuracy_pos n)
        (Iic x) y : ℝ)))
    · intro n
      exact h _ (NNReal.continuous_coe.comp
        (thickenedIndicator (accuracy_pos n) (Iic x)).continuous)
    exact tendsto_pi_nhds.mpr fun s => tendsto_integral_thickenedIndicator_of_isClosed
      (M s).μ isClosed_Iic accuracy_pos accuracy_zero
  simpa only [Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)] using hm.ennreal_ofReal

def Path.kernel (P : Path) : Kernel ℝ ℝ :=
  ⟨fun s => (P.rate s).μ,measurable_laws P.measurable⟩

instance (P : Path) : IsMarkovKernel P.kernel := ⟨fun s => (P.rate s).probability⟩

def kernelLaw (κ : Kernel ℝ ℝ) [IsMarkovKernel κ] (s : ℝ) : Law := clamp (κ s)

theorem kernel_measurable (κ : Kernel ℝ ℝ) [IsMarkovKernel κ] (f : ℝ → ℝ) (hf : Continuous f) :
    Measurable fun s => (kernelLaw κ s).eval f := by
  simp only [kernelLaw,clamp_eval _ hf]
  exact (hf.comp (cut_cont _ _)).stronglyMeasurable.integral_kernel
    (κ := κ) |>.measurable
end RegularCapacity.Columns
end
