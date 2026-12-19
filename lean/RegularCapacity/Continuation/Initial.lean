import RegularCapacity.Continuation.Margin
import RegularCapacity.Split.Necessary

/-!
# The normalized starting laws are those in the scalar initialization
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Continuation

open MeasureTheory Filter Topology Set
open ProbabilityTheory Stochastic MathFin.ItoIntegralL2 Predictable
open scoped InnerProductSpace Real
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}
variable {B : NNReal → Ω → ℝ} {H : IsPreBrownianReal B μ}
variable {s t a b : NNReal} {D : Lp ℝ 2 μ} {P : Columns.Path}
open Smoothing Columns
variable {q : NNReal} {f U : ℝ → ℝ}

def initialLaw (x : ℝ) (U : ℝ → ℝ) :=
  normal.map (fun z => U (√x*z) / √(1-x))

variable (hi : Split.Initialization H P D q f U)

def initAnchor (hi : Split.Initialization H P D q f U) : Anchor H where
  q := q
  lt := hi.row_data.contact.lt
  Y ω := U (path H q ω) / √(1-(q:ℝ))
  seen := (hi.row_data.lipschitz.continuous.measurable.comp
    (Anchor.known (H := H) le_rfl)).div_const _

include hi

theorem initial_match : (initAnchor hi).Matches D := by
  have hr : (initAnchor hi).k = (√(1-(q:ℝ)))⁻¹ := by
    rw [Anchor.k,(initAnchor hi).remaining]
    rfl
  filter_upwards [hi.row_data.payoff,H.mk_ae_eq q] with ω he he'
  rw [hr]
  change U (path H q ω) / _ = _ * (path H q ω + (Bridge.filtration H).predict q D ω)
  rw [show path H q ω = B q ω from he',he,div_eq_mul_inv,mul_comm]

theorem margin_law :
    MeasurePreserving (initAnchor hi).Y μ (initialLaw q U) := by
  let g := fun x => U x / √(1-(q:ℝ))
  have hg : Measurable g := hi.row_data.lipschitz.continuous.measurable.div_const _
  have hm := H.measurable_mk q
  refine ⟨hg.comp hm,?_⟩
  change μ.map (g ∘ path H q) = normal.map (g ∘ (fun x => √(q:ℝ)*x))
  rw [← Measure.map_map hg hm,← Measure.map_map hg (normal_scale q).measurable,
    (normal_scale q).map_eq]
  exact congrArg (Measure.map g) ((motionPath H).hasLaw_eval q).map_eq

theorem margin_nonneg (ω : Ω) : 0 ≤ (initAnchor hi).Y ω :=
  div_nonneg (hi.row_data.nonneg _) (Real.sqrt_nonneg _)

theorem column_law : MeasurePreserving f normal ((tail P q).state 0).μ := by
  rw [start]
  exact hi.column_data.law

end RegularCapacity.Continuation
end
