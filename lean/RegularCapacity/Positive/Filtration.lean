import RegularCapacity.Positive.Deficit

/-!
# The natural observation filtration

Use a measurable version at each deterministic time. For processes
with measurable evaluations one can use the evaluations themselves.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Positive

open MeasureTheory Set Filter Topology
open Columns Projection Remaining
open ProbabilityTheory

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}
variable {B : NNReal → Ω → ℝ}

def generated (B : NNReal → Ω → ℝ) (hm : ∀ t, Measurable (B t)) : Information Ω where
  sigma r := ⨆ (t : NNReal) (_ : (t:ℝ) ≤ r), MeasurableSpace.comap (B t) inferInstance
  mono := by
    intro r s hrs
    exact iSup_le fun t => iSup_le fun ht =>
      le_iSup_of_le t (le_iSup_of_le (ht.trans hrs) le_rfl)
  le := fun _ => iSup_le fun t => iSup_le fun _ => (hm t).comap_le

theorem generated_measurable (hm : ∀ t, Measurable (B t))
    (r : ℝ) (t : NNReal) (ht : (t:ℝ) ≤ r) :
    Measurable[(generated B hm).sigma r] (B t) := by
  apply Measurable.of_comap_le
  exact le_iSup_of_le t (le_iSup_of_le ht le_rfl)

theorem reveals_generated (μ : Measure Ω) (hm : ∀ t, Measurable (B t)) :
    Reveals μ (generated B hm) B := by
  intro r t ht
  exact ⟨B t,(generated_measurable hm r t ht).stronglyMeasurable,EventuallyEq.rfl⟩

def natural (H : IsPreBrownianReal B μ) : Information Ω :=
  generated (fun t => (H.aemeasurable t).mk (B t))
    (fun t => (H.aemeasurable t).measurable_mk)

theorem revealed (H : IsPreBrownianReal B μ) : Reveals μ (natural H) B := by
  intro r t ht
  have h := reveals_generated (B := fun t => (H.aemeasurable t).mk (B t)) μ
    (fun t => (H.aemeasurable t).measurable_mk) r t ht
  exact h.congr (H.aemeasurable t).ae_eq_mk.symm
end RegularCapacity.Positive
end
