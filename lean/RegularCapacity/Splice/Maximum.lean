import RegularCapacity.Splice.Before

/-!
# The full load set for the single-split test
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Splice

open MeasureTheory Filter Topology Set
open ProbabilityTheory Continuation
open scoped Real
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {B : NNReal → Ω → ℝ} {a b Q : ℝ} {f U : ℝ → ℝ}

/-- The continuation can be supplied on a different space from the Brownian
motion on which the remaining-variance problem is posed. -/
theorem realize {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {X : NNReal → Ξ → ℝ} (H : IsPreBrownianReal X ν)
    (ha : 0 < a) (h : Prefix.Data a Q f U) (w : Witness μ a Q f U) :
    Remaining.TestR (RegularCapacity.Positive.natural H) (RegularCapacity.Positive.endpoint H) a := by
  let q : NNReal := ⟨Q,h.range.1.le⟩
  have hs := supply h ha w.initialColumn w.equation w.remaining
  exact ⟨_,hs.full,accept H (q := q) h w ha hs⟩

theorem upper (ha : 0 < a) (h : Prefix.Data a Q f U) (w : Witness μ a Q f U) :
    a ≤ Canonical.value :=
  (Canonical.natural_iff Canonical.observations ha).mp (realize Canonical.observations ha h w)

def smaller (w : Witness μ a Q f U) (hb : b ≤ a) : Witness μ b Q f U where
  __ := w
  budget := by
    filter_upwards [w.budget] with x hx
    exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hb) (Real.sqrt_nonneg _)).trans hx

theorem weaken (h : Prefix.Data a Q f U) (hb : b ≤ a) : Prefix.Data b Q f U :=
  { h with total := (mul_le_mul_of_nonneg_right hb (Prefix.cost_nonneg _)).trans h.total }

/-- The column profile is represented by its locally absolutely continuous version. -/
def admits (μ : Measure Ω) [IsProbabilityMeasure μ] (a : ℝ) : Prop :=
  ∃ Q f U, Prefix.Data a Q f U ∧ Nonempty (Witness μ a Q f U)

def loads (μ : Measure Ω) [IsProbabilityMeasure μ] := {a : ℝ | 0 < a ∧ admits μ a}

theorem iff_value (H : IsPreBrownianReal B μ) (ha : 0 < a) :
    admits μ a ↔ a ≤ Canonical.value := by
  constructor
  · rintro ⟨Q,f,U,h,⟨w⟩⟩
    exact upper ha h w
  intro hb
  obtain ⟨Q,f,U,h,⟨w⟩⟩ := Continuation.attained H
  exact ⟨Q,f,U,weaken (Prefix.of_tests h) hb,⟨smaller w hb⟩⟩

theorem maximum (H : IsPreBrownianReal B μ) : IsGreatest (loads μ) Canonical.value :=
  ⟨⟨Canonical.maximum.1.1,(iff_value H Canonical.maximum.1.1).mpr le_rfl⟩,
    fun _ h => (iff_value H h.1).mp h.2⟩

theorem single_split :
    IsGreatest (loads Canonical.law) Canonical.value ∧
      ∃ Q f U, Split.Tests Canonical.value Q f U ∧
        Nonempty (Witness Canonical.law Canonical.value Q f U) :=
  ⟨maximum Canonical.observations,Continuation.canonical⟩

end RegularCapacity.Splice
end
