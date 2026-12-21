import RegularCapacity.Continuation.Witness
import RegularCapacity.Carry.Maximum

/-!
# Subtract the unit Brownian volatility on the given continuation space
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

def unit (w : Continuation.Witness μ a Q f U) : Space μ w.F 1 :=
  block μ (show (0:NNReal) ≤ 1 by norm_num) (le_refl 1) (MeasurableSet.univ (α := Ω))

theorem unit_eq : ⇑(unit w) =ᵐ[domain μ w.F 1] (fun _ => (1:ℝ)) := by
  let : MeasurableSpace (NNReal × Ω) := w.F.predictable
  refine (block_eq _ _ _).trans ?_
  filter_upwards [ae_fst_mem_Ioc_trimMeasureT (μ := μ) 1 w.F] with z hz
  exact indicator_of_mem (show z ∈ Ioc 0 1 ×ˢ (univ : Set Ω) from ⟨hz,mem_univ _⟩) _

theorem unit_integral : ⇑(Innovation.J w.brownian (unit w)) =ᵐ[μ] w.W 1 := by
  refine (Innovation.step w.brownian _ _ _).trans ?_
  filter_upwards [w.brownian.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hz
  simp [hz]

def drift (w : Continuation.Witness μ a Q f U) := w.integrand - unit w

theorem representative :
    ⇑(drift w) =ᵐ[domain μ w.F 1] fun z => w.sigma z.1 z.2 - 1 := by
  let : MeasurableSpace (NNReal × Ω) := w.F.predictable
  filter_upwards [Lp.coeFn_sub w.integrand (unit w),unit_eq w,w.representative] with z hx hy hz
  rw [drift,hx,Pi.sub_apply,hy,hz]
  rfl

theorem bounded : ∀ᵐ z ∂domain μ w.F 1, drift w z ∈ Icc (-1:ℝ) 0 := by
  filter_upwards [representative w] with z hz
  rw [hz]
  exact ⟨by linarith [(w.range z.1 z.2).1],sub_nonpos.mpr (w.range _ _).2⟩

def final (w : Continuation.Witness μ a Q f U) := Innovation.J w.brownian (drift w)

def estimate (w : Continuation.Witness μ a Q f U) (s : NNReal) :=
  itoProcessCLM w.brownian 1 s w.brownian.measurable_eval (drift w)

theorem known (s : NNReal) : AEStronglyMeasurable[w.F s] (estimate w s) μ :=
  itoProcessCLM_aeStronglyMeasurable w.brownian 1 s w.brownian.measurable_eval (drift w)

theorem centered : μ[⇑(final w) | w.F 0] =ᵐ[μ] (fun _ => (0:ℝ)) :=
  Innovation.centered w.brownian _

theorem margin : ∀ᵐ ω ∂μ, 0 ≤ w.Y ω + w.W 1 ω + final w ω := by
  unfold final drift
  rw [map_sub]
  filter_upwards [w.terminal,unit_integral w,Lp.coeFn_sub (Innovation.J w.brownian w.integrand)
    (Innovation.J w.brownian (unit w))] with ω hh hm he
  rw [he,Pi.sub_apply,hm]
  linarith only [hh]

end RegularCapacity.Restart
end
