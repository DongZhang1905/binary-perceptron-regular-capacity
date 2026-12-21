import RegularCapacity.SingleSplit.Test

/-!
# Single-split and remaining-variance feasibility are equivalent
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.SingleSplit

open MeasureTheory Filter Topology Set
open ProbabilityTheory Continuation
open scoped Real
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {B : NNReal → Ω → ℝ} {a b Q : ℝ} {f U : ℝ → ℝ}
open Smoothing WeakDerivative
variable {g : ℝ → ℝ}

def loads (μ : Measure Ω) [IsProbabilityMeasure μ] := {a : ℝ | 0 < a ∧ admits μ a}

theorem upper (ha : 0 < a) (h : Initial a Q f g U) (w : Witness μ a Q f U) :
    a ≤ Canonical.value := Splice.upper ha h.data w

theorem iff_value (H : IsPreBrownianReal B μ) (ha : 0 < a) :
    admits μ a ↔ a ≤ Canonical.value := equivalent.trans (Splice.iff_value H ha)

theorem iff_remaining (H : IsPreBrownianReal B μ) (ha : 0 < a) :
    admits μ a ↔ Remaining.TestR (RegularCapacity.Positive.natural H)
      (RegularCapacity.Positive.endpoint H) a :=
  (iff_value H ha).trans (Canonical.natural_iff H ha).symm

theorem maximum (H : IsPreBrownianReal B μ) : IsGreatest (loads μ) Canonical.value :=
  ⟨⟨Canonical.maximum.1.1,(iff_value H Canonical.maximum.1.1).mpr le_rfl⟩,
    fun _ h => (iff_value H h.1).mp h.2⟩

theorem tight (H : IsPreBrownianReal B μ) :
    ∃ Q f g U, Initial Canonical.value Q f g U ∧
      Canonical.value * energy (displacement Q U) = Split.covariance f ^ 2 ∧
      Nonempty (Witness μ Canonical.value Q f U) := by
  obtain ⟨Q,f,U,h,hw⟩ := Continuation.attained H
  exact ⟨Q,f,deriv f,U,initial (Prefix.of_tests h),h.tight,hw⟩

/-- The Brownian variational value is attained by a single split. -/
theorem single_split :
    IsGreatest (loads Canonical.law) Canonical.value ∧
      ∃ Q f g U, Initial Canonical.value Q f g U ∧
        Canonical.value * energy (displacement Q U) = Split.covariance f ^ 2 ∧
        Nonempty (Witness Canonical.law Canonical.value Q f U) :=
  ⟨maximum Canonical.observations,tight Canonical.observations⟩

end RegularCapacity.SingleSplit
end
