import RegularCapacity.Restart.Budget
import RegularCapacity.Restart.Paths

/-!
# Encode each revealed Itô prediction by the observations available at that time
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Restart

open MeasureTheory Filter Topology Set
open ProbabilityTheory Predictable MathFin.ItoIntegralL2
open MathFin.FilteredIto.CommonPredictable MathFin.FilteredIto.CommonProcessGeneral
open scoped Real
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {a Q : ℝ} {f U : ℝ → ℝ} {s : NNReal}
variable (w : Continuation.Witness μ a Q f U)
open Canonical (law Paths)
open Continuation (initialLaw)
variable {X : Lp ℝ 2 μ}

def inputs (Q : ℝ) (U : ℝ → ℝ) := (initialLaw Q U).prod law

theorem observes : MeasurePreserving (read w.Y w.W) μ (inputs Q U) :=
  joint_law w.initialRow w.brownian.toIsPreBrownianReal w.brownian.measurable_eval w.independent

structure Code (w : Continuation.Witness μ a Q f U) (s : NNReal) (X : Lp ℝ 2 μ) where
  rule : Sample → ℝ
  meas : Measurable rule
  value : ⇑X =ᵐ[μ] (rule ∘ stop s) ∘ read w.Y w.W

def encode (h : AEStronglyMeasurable[w.F s] X μ) : Code w s X := by
  have hl : w.F s ≤ MeasurableSpace.comap (stop s ∘ read w.Y w.W) inferInstance := by
    rw [w.joint]
    exact past_le w.brownian.measurable_eval s
  have he := Bridge.factor (h.mono hl)
  exact ⟨he.choose,he.choose_spec.1,he.choose_spec.2⟩

namespace Code
variable {w} (c : Code w s X)

def payoff := c.rule ∘ stop s

theorem measurable : Measurable c.payoff := c.meas.comp (stop_meas _)

theorem mem : MemLp c.payoff 2 (inputs Q U) := by
  rw [← (observes w).map_eq,memLp_map_measure_iff
    c.measurable.aestronglyMeasurable (observes w).measurable.aemeasurable]
  exact (Lp.memLp X).ae_eq c.value

theorem energy : (∫ z, c.payoff z ^ 2 ∂inputs Q U) = ‖X‖^2 := by
  rw [← Polarization.pull (observes w) c.mem.integrable_sq.aestronglyMeasurable,MathFin.lp_two_norm_sq]
  exact integral_congr_ae (c.value.symm.pow_const 2)

theorem distance {Y : Lp ℝ 2 μ} {t : NNReal} (d : Code w t Y) :
    (∫ z, (c.payoff z-d.payoff z)^2 ∂inputs Q U) = ‖X-Y‖^2 := by
  have hi : MemLp (fun z => c.payoff z - d.payoff z) 2 (inputs Q U) := c.mem.sub d.mem
  rw [← Polarization.pull (observes w) hi.integrable_sq.aestronglyMeasurable,MathFin.lp_two_norm_sq]
  exact integral_congr_ae (((Lp.coeFn_sub X Y).trans (c.value.sub d.value)).symm.pow_const 2)

end Code

end RegularCapacity.Restart
end
