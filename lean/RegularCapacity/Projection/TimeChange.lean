import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.Linarith

/-!
# Substitution by the column clock

The clock is an indefinite integral against an atomless time measure.
For a level in its range, the last time at that level gives the entire
preimage of the lower half-line, up to a null set. No inverse slope
enters the change of variables.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Projection

open MeasureTheory Filter Topology

open Set

structure TimeChange (μ : Measure ℝ) (t : ℝ → ℝ) where
  U : ℝ
  V : ℝ
  start : ℝ
  T : ℝ → ℝ
  order : U ≤ V
  supported : ∀ᵐ x ∂μ, x ∈ Icc U V
  initial : 0 ≤ start
  nonneg : ∀ x, 0 ≤ T x
  measurable : Measurable T
  integrable : Integrable T μ
  cumulative : ∀ x, t x = start + ∫ y in Iic x, T y ∂μ
  terminal : t V = 1

namespace TimeChange

variable {μ : Measure ℝ} {t : ℝ → ℝ} (C : TimeChange μ t)

include C in
theorem monotone : Monotone t := by
  intro x y h
  rw [C.cumulative,C.cumulative y]
  exact add_le_add_right (setIntegral_mono_set C.integrable.integrableOn
    (Eventually.of_forall C.nonneg) (Eventually.of_forall (Iic_subset_Iic.mpr h))) _

variable [NullSingletonClass μ]

theorem at_start : t C.U = C.start := by
  rw [C.cumulative,integral_Iic_eq_integral_Iio]
  have he : Iio C.U =ᵐ[μ] (∅ : Set ℝ) := by
    filter_upwards [C.supported] with x hx
    exact (iff_of_false (not_lt.mpr hx.1) (notMem_empty _))
  rw [setIntegral_congr_set he,setIntegral_empty,add_zero]

theorem continuous : ContinuousOn t (Icc C.U C.V) := by
  have hi : IntegrableOn C.T (Iic C.V) μ := C.integrable.integrableOn
  exact (continuousOn_const.add
    (hi.continuousOn_Iic_primitive_Iic.mono Icc_subset_Iic_self)).congr
    (fun x _ => C.cumulative x)

theorem last {r : ℝ} (hr : C.start ≤ r) :
    ∃ u, t u = min 1 r ∧ t ⁻¹' Iic r =ᵐ[μ] Iic u := by
  have h0 : C.start ≤ 1 := C.at_start.symm.le.trans
    ((C.monotone C.order).trans_eq C.terminal)
  have h : min 1 r ∈ Icc (t C.U) (t C.V) := by
    rw [C.at_start,C.terminal]
    exact ⟨le_min h0 hr, min_le_left _ _⟩
  let S := {x | x ∈ Icc C.U C.V ∧ t x = min 1 r}
  obtain ⟨v,hv,he⟩ := intermediate_value_Icc C.order C.continuous h
  have hs : IsCompact S := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_eq C.continuous (continuousOn_const (c := min 1 r))) fun _ h => h.1
  obtain ⟨u,hu⟩ := hs.exists_isGreatest ⟨v,hv,he⟩
  refine ⟨u,hu.1.2,?_⟩
  filter_upwards [C.supported] with x hx
  change t x ≤ r ↔ x ≤ u
  constructor
  · intro hxr
    rcases le_total x u with hxu|hux
    · exact hxu
    apply hu.2
    exact ⟨hx, le_antisymm (le_min ((C.monotone hx.2).trans_eq C.terminal) hxr)
      (hu.1.2.ge.trans (C.monotone hux))⟩
  · exact fun hxu => ((C.monotone hxu).trans_eq hu.1.2).trans (min_le_right _ _)

end TimeChange
end RegularCapacity.Projection
end
