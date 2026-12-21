import RegularCapacity.Restart.Transfer
import RegularCapacity.Splice.Columns

/-!
# Realizing the initial row and its correction on the original Brownian motion
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Splice

open MeasureTheory Filter Topology Set
open ProbabilityTheory Stochastic Continuation Smoothing Bridge Projection
open RegularCapacity.Positive (endpoint)
open scoped Real
variable {Ξ : Type*} [n : MeasurableSpace Ξ] {ν : Measure Ξ}
variable {B : NNReal → Ξ → ℝ} (H : IsPreBrownianReal B ν)
variable {q s t : NNReal} {a : ℝ} {f U : ℝ → ℝ}
variable (h : Prefix.Data a q f U)

def anchor (H : IsPreBrownianReal B ν) (h : Prefix.Data a q f U) : Anchor H where
  q := q
  lt := NNReal.coe_lt_coe.mp h.range.2
  Y ω := U (path H q ω) / √(1-(q:ℝ))
  seen := (h.lipschitz.continuous.measurable.comp
    (Anchor.known (H := H) le_rfl)).div_const _

theorem start_law : MeasurePreserving (anchor H h).Y ν (initialLaw q U) := by
  let g := fun x => U x / √(1-(q:ℝ))
  have hg : Measurable g := h.lipschitz.continuous.measurable.div_const _
  have hm := H.measurable_mk q
  refine ⟨hg.comp hm,?_⟩
  change ν.map (g ∘ path H q) = normal.map (g ∘ (fun x => √(q:ℝ)*x))
  rw [← Measure.map_map hg hm,← Measure.map_map hg (normal_scale q).measurable,
    (normal_scale q).map_eq]
  exact congrArg (Measure.map g) ((motionPath H).hasLaw_eval q).map_eq

include h in
theorem initial_mem : MemLp (shift U ∘ path H q) 2 ν := by
  have hp : MeasurePreserving (path H q) ν (gaussianReal 0 q) :=
    ⟨H.measurable_mk _,((motionPath H).hasLaw_eval q).map_eq⟩
  have hm : Measurable (shift U) := h.lipschitz.continuous.measurable.sub measurable_id
  have hi : MemLp (shift U) 2 (gaussianReal 0 q) := by
    rw [← (normal_scale q).map_eq,memLp_map_measure_iff hm.aestronglyMeasurable
      (normal_scale q).measurable.aemeasurable]
    exact h.shift_mem
  exact hi.comp_measurePreserving hp

def start (H : IsPreBrownianReal B ν) (h : Prefix.Data a q f U) :=
  (initial_mem H h).toLp _

theorem start_eq : ⇑(start H h) =ᵐ[ν] shift U ∘ path H q := (initial_mem H h).coeFn_toLp

theorem start_seen : AEStronglyMeasurable[past H q] (start H h) ν := by
  have hm : Measurable[past H q] (shift U ∘ path H q) :=
    (h.lipschitz.continuous.measurable.sub measurable_id).comp (Anchor.known (H := H) le_rfl)
  exact hm.aestronglyMeasurable.congr (start_eq H h).symm

variable [IsProbabilityMeasure ν]

theorem fixed {X : Lp ℝ 2 ν} (hx : AEStronglyMeasurable[past H s] X ν) :
    (filtration H).predict s X = X := by
  apply Lp.ext
  exact (predict_eq H s X).trans (condExp_of_aestronglyMeasurable' ((past H).le s) hx
    ((Lp.memLp X).integrable (by norm_num)))

end RegularCapacity.Splice
end
