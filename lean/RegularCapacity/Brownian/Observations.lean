import RegularCapacity.Positive.Filtration
import Mathlib.Probability.ConditionalExpectation

/-!
# Past and future of the chosen Brownian versions
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Brownian

open MeasureTheory Filter Topology Set
open ProbabilityTheory Projection RegularCapacity.Positive
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}
variable {B : NNReal → Ω → ℝ}

variable (H : IsPreBrownianReal B μ)

def obs (H : IsPreBrownianReal B μ) (t : NNReal) := (H.aemeasurable t).mk (B t)

theorem obs_eq (t : NNReal) : B t =ᵐ[μ] obs H t := (H.aemeasurable t).ae_eq_mk

theorem obs_meas (t : NNReal) : Measurable (obs H t) := (H.aemeasurable t).measurable_mk

theorem motion : IsPreBrownianReal (obs H) μ := H.congr (obs_eq H)

def hist (H : IsPreBrownianReal B μ) (s : NNReal) (ω : Ω) (t : Iic s) := obs H t ω

def future (H : IsPreBrownianReal B μ) (s : NNReal) (ω : Ω) (t : NNReal) :=
  obs H (s+t) ω - obs H s ω

abbrev info (H : IsPreBrownianReal B μ) (s : NNReal) := (natural H).sigma s

theorem info_le (s : NNReal) : info H s ≤ m := (natural H).le _

theorem info_mono : Monotone (info H) :=
  fun _ _ h => (natural H).mono (NNReal.coe_le_coe.2 h)

theorem known {t s : NNReal} (ht : t ≤ s) : Measurable[info H s] (obs H t) :=
  generated_measurable (obs_meas H) _ t (NNReal.coe_le_coe.2 ht)

theorem hist_meas (s : NNReal) : Measurable[info H s] (hist H s) :=
  @Measurable.of_eval Ω _ _ (info H s) _ (hist H s) fun i => known H i.property

theorem info_eq (s : NNReal) : info H s = MeasurableSpace.comap (hist H s) inferInstance := by
  apply le_antisymm _ (hist_meas H s).comap_le
  apply iSup_le
  intro t
  apply iSup_le
  intro ht
  exact ((measurable_pi_apply (⟨t,ht⟩ : Iic s)).comp
    (Measurable.of_comap_le (f := hist H s) le_rfl)).comap_le

theorem future_meas (s : NNReal) : Measurable (future H s) :=
  Measurable.of_eval fun _ => (obs_meas H _).sub (obs_meas H _)

theorem future_indep (s : NNReal) :
    Indep (MeasurableSpace.comap (future H s) inferInstance) (info H s) μ := by
  rw [info_eq]
  exact (motion H).indepFun_shift s

end RegularCapacity.Brownian
end
