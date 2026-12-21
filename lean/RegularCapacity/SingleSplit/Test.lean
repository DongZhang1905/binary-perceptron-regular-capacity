import RegularCapacity.WeakDerivative.Representative
import RegularCapacity.Splice.Maximum

/-!
# The initialization tests with a weak derivative in Gaussian L²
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

/-- The two scalar tests. The derivative of f is given only by testing
against smooth compactly supported functions. -/
structure Initial (a Q : ℝ) (f g U : ℝ → ℝ) : Prop where
  range : Q ∈ Ioo (0:ℝ) 1
  mono : Monotone f
  odd : Function.Odd f
  bound : ∀ x, f x ∈ Icc (-1:ℝ) 1
  weak : IsWeak f g
  derivative : MemLp g 2 normal
  variance : energy f = Q
  margin : ∀ x, 0 ≤ U x
  monotone : Monotone U
  lipschitz : LipschitzWith 1 U
  total : a * energy (displacement Q U) ≤ Split.covariance f ^ 2
  slope : energy g * energy (deriv (displacement Q U)) ≤ Q * energy (displacement Q U)

theorem Initial.data (h : Initial a Q f g U) : Prefix.Data a Q f U := by
  have hv : MemLp f 2 normal := MemLp.of_bound h.mono.measurable.aestronglyMeasurable 1
    (Eventually.of_forall fun x => abs_le.mpr (h.bound x))
  obtain ⟨hc,hd,he⟩ := regular h.mono h.odd hv h.derivative h.weak
  exact ⟨h.range,h.mono,h.odd,h.bound,hc,hd,h.variance,h.margin,h.monotone,h.lipschitz,
    h.total,by rw [he]; exact h.slope⟩

theorem initial (h : Prefix.Data a Q f U) : Initial a Q f (deriv f) U :=
  ⟨h.range,h.mono,h.odd,h.bound,of_absolute h.absolute .rfl,h.derivative,h.variance,
    h.margin,h.monotone,h.lipschitz,h.total,h.slope⟩

def admits (μ : Measure Ω) [IsProbabilityMeasure μ] (a : ℝ) : Prop :=
  ∃ Q f g U, Initial a Q f g U ∧ Nonempty (Witness μ a Q f U)

theorem equivalent : admits μ a ↔ Splice.admits μ a := by
  constructor
  · rintro ⟨Q,f,g,U,h,hw⟩
    exact ⟨Q,f,U,h.data,hw⟩
  rintro ⟨Q,f,U,h,hw⟩
  exact ⟨Q,f,deriv f,U,initial h,hw⟩

end RegularCapacity.SingleSplit
end
