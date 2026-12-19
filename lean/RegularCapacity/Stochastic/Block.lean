import RegularCapacity.Stochastic.Version
import RegularCapacity.Predictable.Bounds
import MathFin.Probability.Brownian.Ito.ItoIntegralCLM
import MathFin.Probability.Brownian.Ito.ItoIntegralCovariation

/-!
# Transfer a predictable block from the continuous process to the original observations
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Stochastic

open MeasureTheory Filter Topology Set
open ProbabilityTheory Projection RegularCapacity.Positive Brownian
open scoped InnerProductSpace
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {B : NNReal → Ω → ℝ} (H : IsPreBrownianReal B μ)
variable {D W : Lp ℝ 2 μ} {P : Columns.Path} {s t : NNReal}
open Bridge
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM MathFin.FilteredIto.CommonPredictable
open Predictable

open MathFin.FilteredIto.CommonL2
open MathFin.ItoIntegralCovariation

abbrev motionPath := H.isBrownianReal_mk.toIsPreBrownianReal
abbrev Integrand := Space μ (past H) 1
abbrev ν := domain μ (past H) 1
abbrev ito := itoIntegralCLM (motionPath H) 1 H.measurable_mk

theorem norm (f : Integrand H) : ‖ito H f‖ = ‖f‖ :=
  itoIntegralCLM_norm (motionPath H) 1 H.measurable_mk f

theorem scalar (f g : Integrand H) : ⟪ito H f,ito H g⟫_ℝ = ⟪f,g⟫_ℝ :=
  inner_itoIntegralCLM (motionPath H) 1 H.measurable_mk f g

variable {A : Set Ω}

theorem step_integral (hs : s ≤ t) (ht : t ≤ 1) (ha : MeasurableSet[past H s] A) :
    ⇑(ito H (block μ hs ht ha)) =ᵐ[μ] A.indicator (fun ω => path H t ω - path H s ω) := by
  unfold ito block
  rw [itoIntegralCLM_simpleAssemblyHorizon]
  exact (MemLp.coeFn_toLp _).trans
    (EventuallyEq.of_eq (itoSimple_iocSPT (past H) H.measurable_mk hs ht ha))

theorem event_transfer (hs : s ≤ t) (ht : t ≤ 1) (ha : MeasurableSet[past H s] A) :
    ∃ E : Set Ω, MeasurableSet[info H s] E ∧
      ⇑(ito H (block μ hs ht ha)) =ᵐ[μ] E.indicator (delta H s t) := by
  obtain ⟨E,he,hae⟩ := event H ha
  refine ⟨E,he,(step_integral H hs ht ha).trans ?_⟩
  filter_upwards [coincide H s,coincide H t,hae] with ω hx hy hw
  by_cases hz : ω ∈ A
  · simp [hz,hw.mp hz,delta,hx,hy]
  simp [hz,mt hw.mpr hz]

end RegularCapacity.Stochastic
end
