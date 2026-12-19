import RegularCapacity.Response.Covariance
import BrownianMotion.Gaussian.BrownianMotion
import MathFin.Probability.Brownian.Ito.IntegralBase

/-!
# The continuous modification has the same past events modulo null sets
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
open MathFin.ItoIntegralL2

abbrev path := H.mk
abbrev past := natFiltration H.measurable_mk

omit [IsProbabilityMeasure μ] in
theorem coincide (t : NNReal) : path H t =ᵐ[μ] obs H t :=
  (H.mk_ae_eq t).trans (obs_eq H t)

omit [IsProbabilityMeasure μ] in
theorem past_le (s : NNReal) : past H s ≤ eventuallyMeasurableSpace (info H s) (ae μ) := by
  apply iSup_le
  intro i
  apply iSup_le
  intro hi
  exact (show Measurable[eventuallyMeasurableSpace (info H s) (ae μ)] (path H i) from
    (Brownian.known H hi).eventuallyMeasurable_of_eventuallyEq (coincide H i)).comap_le

omit [IsProbabilityMeasure μ] in
theorem info_le_past (s : NNReal) : info H s ≤ eventuallyMeasurableSpace (past H s) (ae μ) := by
  apply iSup_le
  intro i
  apply iSup_le
  intro hi
  have hm : Measurable[past H s] (path H i) := Measurable.of_comap_le
    (le_iSup_of_le i (le_iSup_of_le (NNReal.coe_le_coe.mp hi) le_rfl))
  exact (show Measurable[eventuallyMeasurableSpace (past H s) (ae μ)] (obs H i) from
    hm.eventuallyMeasurable_of_eventuallyEq (coincide H i).symm).comap_le

theorem joined {n k : MeasurableSpace Ω} (hn : n ≤ m) (hk : k ≤ m)
    (he : k ≤ eventuallyMeasurableSpace n (ae μ)) {f : Ω → ℝ} (hf : Integrable f μ) :
    μ[f | n] =ᵐ[μ] μ[f | n ⊔ k] := by
  have h : n ⊔ k ≤ eventuallyMeasurableSpace n (ae μ) :=
    sup_le le_eventuallyMeasurableSpace he
  refine ae_eq_condExp_of_forall_setIntegral_eq (sup_le hn hk) hf
    (fun _ _ _ => integrable_condExp.integrableOn) ?_
    ((stronglyMeasurable_condExp.mono le_sup_left).aestronglyMeasurable)
  intro A ha _
  obtain ⟨E,hE,hAE⟩ := h A ha
  rw [setIntegral_congr_set hAE,setIntegral_congr_set hAE,setIntegral_condExp hn hf hE]

theorem predict_eq (s : NNReal) (D : Lp ℝ 2 μ) :
    ⇑((filtration H).predict s D) =ᵐ[μ] μ[D | past H s] := by
  have hf := (Lp.memLp D).integrable (by norm_num : (1:ENNReal) ≤ 2)
  have hl := joined (info_le H s) ((past H).le s) (past_le H s) hf
  have hr := joined ((past H).le s) (info_le H s) (info_le_past H s) hf
  rw [sup_comm (past H s)] at hr
  exact ((natural H).prediction s D).trans (hl.trans hr.symm)

omit [IsProbabilityMeasure μ] in
theorem event {A : Set Ω} (ha : MeasurableSet[past H s] A) :
    ∃ E, MeasurableSet[info H s] E ∧ A =ᵐ[μ] E :=
  past_le H s A ha

end RegularCapacity.Stochastic
end
