import RegularCapacity.Restart.Code

/-!
# The terminal rule has mean zero for almost every starting margin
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

def output (w : Continuation.Witness μ a Q f U) :=
  encode w (X := final w) (s := 1) (Innovation.terminal w.brownian (drift w))

def atTime (w : Continuation.Witness μ a Q f U) (s : NNReal) :=
  encode w (known w s)

theorem centered_seed :
    μ[⇑(final w) | MeasurableSpace.comap w.Y inferInstance] =ᵐ[μ] (fun _ => (0:ℝ)) := by
  have hl : MeasurableSpace.comap w.Y inferInstance ≤ w.F 0 := by
    rw [w.joint]
    exact le_sup_left
  refine (condExp_condExp_of_le hl (w.F.le 0)).symm.trans
    ((condExp_congr_ae (centered w)).trans ?_)
  exact EventuallyEq.of_eq condExp_zero

theorem mean_zero :
    ∀ᵐ y ∂initialLaw Q U, Bridge.marginal law (output w).payoff y = 0 := by
  have hm := w.initialRow.measurable
  have hp := law_path w.brownian.toIsPreBrownianReal w.brownian.measurable_eval
  have hi : Integrable ((output w).payoff ∘ read w.Y w.W) μ :=
    ((Lp.memLp (final w)).integrable (by norm_num)).congr (output w).value
  have he := Bridge.product_conditional hm hp.measurable w.independent (output w).measurable hi
  rw [hp.map_eq] at he
  rw [← w.initialRow.map_eq,ae_map_iff hm.aemeasurable
    (measurableSet_eq_fun (Bridge.meas_marginal law (output w).measurable) measurable_const)]
  exact he.symm.trans ((condExp_congr_ae (output w).value.symm).trans (centered_seed w))

theorem feasible :
    ∀ᵐ z ∂inputs Q U, 0 ≤ z.1 + z.2 1 + (output w).payoff z := by
  have hm : Measurable (fun z : Sample => z.1 + z.2 1 + (output w).payoff z) :=
    by have := (output w).measurable; fun_prop
  rw [← (observes w).map_eq,ae_map_iff (observes w).measurable.aemeasurable
    (measurableSet_le measurable_const hm)]
  filter_upwards [(output w).value,margin w] with ω he hh
  rw [he] at hh
  exact hh

end RegularCapacity.Restart
end
