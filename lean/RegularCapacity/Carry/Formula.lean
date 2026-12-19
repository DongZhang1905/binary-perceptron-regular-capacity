import RegularCapacity.Stochastic.Rate

/-!
# Every predictable integrand has the same cost in real time and in predictable measure
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Carry

open MeasureTheory Filter Topology Set
open ProbabilityTheory Projection RegularCapacity.Positive Brownian
open scoped InnerProductSpace
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {B : NNReal → Ω → ℝ} (H : IsPreBrownianReal B μ)
variable {D W : Lp ℝ 2 μ} {P : Columns.Path} {s t : NNReal}
open Bridge
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM MathFin.FilteredIto.CommonPredictable
open Stochastic
open MathFin.ItoIntegralProcessGeneral
variable {f : Integrand H}
variable {x a : ℝ}

def density (f : Integrand H) (r : ℝ) := ∫ ω, f (r.toNNReal,ω)^2 ∂μ

theorem formula (hs : s ≤ t) (ht : t ≤ 1) (f : Integrand H) :
    (∫ z in Ioc s t ×ˢ (univ : Set Ω), f z^2 ∂Stochastic.ν H) =
      ∫ r in Ioc (s:ℝ) t, density H f r := by
  have hm : Measurable[(past H).predictable] (fun z => f z ^ 2) :=
    (Lp.stronglyMeasurable f).measurable.pow_const _
  have hi := (memLp_two_iff_integrable_sq
    (memLp_prod_of_lp 1 (past H) f).aestronglyMeasurable).mp (memLp_prod_of_lp 1 (past H) f)
  refine (setIntegral_trim (μ := (timeMeasureT 1).prod μ) (past H).predictable_le_prod hm.stronglyMeasurable
      (measurableSet_predictable_Ioc_prod s t MeasurableSet.univ)).symm.trans ?_
  rw [setIntegral_prod _ hi.integrableOn,Measure.restrict_univ,timeMeasureT,
    Measure.restrict_restrict_of_subset (Ioc_subset_Ioc (show 0 ≤ s by positivity) ht),
    ← intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hs),
    ← setIntegral_timeMeasure_Ioc_eq_intervalIntegral hs]
  simp only [density,Real.toNNReal_coe]

theorem total (f : Integrand H) :
    ‖f‖^2 = ∫ r in Ioc (0:ℝ) 1, density H f r := by
  have he := formula H (show (0:NNReal) ≤ 1 by norm_num) le_rfl f
  rw [NNReal.coe_zero,NNReal.coe_one] at he
  let : MeasurableSpace (NNReal × Ω) := (past H).predictable
  have hc : (Ioc (0:NNReal) 1 ×ˢ (univ : Set Ω)) =ᵐ[Stochastic.ν H] univ := by
    filter_upwards [ae_fst_mem_Ioc_trimMeasureT (μ := μ) 1 (past H)] with z hz
    exact ⟨fun _ => mem_univ _,fun _ => ⟨hz,mem_univ _⟩⟩
  rw [setIntegral_congr_set hc,Measure.restrict_univ] at he
  refine Eq.trans ?_ he
  rw [← real_inner_self_eq_norm_sq,Response.pairing .rfl .rfl]
  simp only [sq]

theorem remaining_energy (hs : s ≤ 1) (f : Integrand H) :
    ‖(filtration H).residual s (ito H f)‖^2 =
    ∫ r in Ioc (s:ℝ) 1, density H f r := by
  have ha : ⇑((filtration H).residual s (ito H f)) =ᵐ[μ]
      fun ω => integralAt H 1 f ω - integralAt H s f ω := by
    have hx := (predict_eq H s (ito H f)).trans (process H hs f)
    rw [show integralAt H 1 f = ito H f from
      itoProcessCLM_terminal_eq (motionPath H) 1 H.measurable_mk f]
    exact (Lp.coeFn_sub _ _).trans (EventuallyEq.rfl.sub hx)
  rw [← real_inner_self_eq_norm_sq,Response.pairing ha ha]
  have he := (clm_band_energy (motionPath H) H.measurable_mk f hs le_rfl).trans
    (formula H hs le_rfl f)
  simpa only [NNReal.coe_one,sq] using he

end RegularCapacity.Carry
end
