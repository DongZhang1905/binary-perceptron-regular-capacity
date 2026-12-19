import RegularCapacity.Stochastic.Representation
import MathFin.Probability.Brownian.Ito.ItoIntegralProcessIsometry

/-!
# A single integrand realizes every prediction and every band of remaining energy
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
open MathFin.ItoIntegralProcessGeneral
variable {f : Integrand H}

abbrev integralAt (t : NNReal) :=
  itoProcessCLM (motionPath H) 1 t H.measurable_mk

theorem process (ht : t ≤ 1) (f : Integrand H) :
    μ[⇑(ito H f) | past H t] =ᵐ[μ] ⇑(integralAt H t f) := by
  have he := itoIntegralProcessGen_isMartingale (motionPath H) 1 H.measurable_mk f ht
  rw [itoProcessCLM_terminal_eq] at he
  exact he

theorem predict (ht : t ≤ 1) (hf : Represents H D f) :
    ⇑((filtration H).predict t D) =ᵐ[μ]
      fun ω => (∫ x, D x ∂μ) + integralAt H t f ω := by
  refine (predict_eq H t D).trans ((condExp_congr_ae hf).trans ?_)
  have hi := (Lp.memLp (ito H f)).integrable (by norm_num : (1:ENNReal) ≤ 2)
  exact (condExp_add (integrable_const (∫ x, D x ∂μ)) hi (past H t)).trans
    ((condExp_const ((past H).le t) (∫ x, D x ∂μ)).eventuallyEq.add (process H ht f))

theorem band (hs : s ≤ t) (ht : t ≤ 1) (hf : Represents H D f) :
    ‖(filtration H).predict t D - (filtration H).predict s D‖^2 =
      ∫ z in Ioc s t ×ˢ (univ : Set Ω), f z ^ 2 ∂ν H := by
  let d := (filtration H).predict t D - (filtration H).predict s D
  have he : ⇑d =ᵐ[μ] fun ω => integralAt H t f ω - integralAt H s f ω := by
    filter_upwards [predict H ht hf,predict H (hs.trans ht) hf,Lp.coeFn_sub
      ((filtration H).predict t D) ((filtration H).predict s D)] with ω hx hy hz
    simp only [d,hz,Pi.sub_apply,hx,hy,add_sub_add_left_eq_sub]
  rw [← real_inner_self_eq_norm_sq,Response.pairing he he]
  simpa only [sq] using clm_band_energy (motionPath H) H.measurable_mk f hs ht

theorem loss (hs : s ≤ t) (ht : t ≤ 1) (hf : Represents H D f) :
    row H D s - row H D t =
      Remaining.threshold (natural H) (endpoint H) *
        ∫ z in Ioc s t ×ˢ (univ : Set Ω), f z ^ 2 ∂ν H := by
  rw [← band H hs ht hf,step_energy _ (NNReal.coe_le_coe.mpr hs),mul_sub]
  rfl

theorem terminal_energy (hd : Tightness.Optimum (natural H) (endpoint H) P D)
    (hs : s ≤ 1) (hf : Represents H D f) :
    row H D s = Remaining.threshold (natural H) (endpoint H) *
      ∫ z in Ioc s 1 ×ˢ (univ : Set Ω), f z ^ 2 ∂ν H := by
  have hx := hd.admissible.2 1 (right_mem_Icc.mpr zero_le_one)
  rw [capacityAt,Ioc_self,setIntegral_empty] at hx
  have hz : row H D 1 = 0 :=
    le_antisymm hx (mul_nonneg (pos H).le (sq_nonneg _))
  simpa only [NNReal.coe_one,hz,sub_zero] using loss H hs le_rfl hf

end RegularCapacity.Stochastic
end
