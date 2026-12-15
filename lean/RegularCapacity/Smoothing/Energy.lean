import RegularCapacity.Smoothing.Normal

/-!
# Displacement energy at a tight endpoint
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Smoothing

open MeasureTheory Filter Topology Set
open Polarization Bridge Remaining
open ProbabilityTheory Projection RegularCapacity.Positive
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}
variable {B : NNReal → Ω → ℝ}
open Brownian Tightness
variable (H : IsPreBrownianReal B μ) {s t r : NNReal}
variable [IsProbabilityMeasure μ] {P : Columns.Path} {D : Lp ℝ 2 μ}
variable {q : NNReal}
variable {U f : ℝ → ℝ}

def Represents (H : IsPreBrownianReal B μ) (D : Lp ℝ 2 μ) (q : NNReal) (U : ℝ → ℝ) : Prop :=
  ∀ᵐ ω ∂μ, B q ω + (filtration H).predict q D ω = U (B q ω)

omit [IsProbabilityMeasure μ] in
theorem pred (h : Represents H D q U) :
    ⇑((filtration H).predict q D) =ᵐ[μ] shift U ∘ obs H q := by
  filter_upwards [h,obs_eq H q] with ω hw he
  rw [Function.comp_apply,shift,← he,← hw]
  ring

omit [IsProbabilityMeasure μ] in
theorem formula (h : Represents H D q U) (hm : Measurable U) :
    ‖(filtration H).predict q D‖^2 = energy (displacement q U) := by
  have hp : MeasurePreserving (obs H q) μ (gaussianReal 0 q) :=
    ⟨obs_meas H q,((motion H).hasLaw_eval q).map_eq⟩
  have hh : Measurable (fun x => shift U x ^ 2) := (hm.sub measurable_id).pow_const 2
  rw [norm_sq]
  refine (integral_congr_ae ?_).trans ((pull hp hh.aestronglyMeasurable).trans
    (pull (normal_scale q) hh.aestronglyMeasurable).symm)
  filter_upwards [pred H h] with ω he
  rw [he]
  rfl

theorem capacity_split (P : Columns.Path) (hq : q ≤ 1) :
    (∫ s in Ioc 0 (q:ℝ), P.h s^2) + capacityAt P.h q = capacityAt P.h 0 := by
  have h : (q:ℝ) ≤ 1 := NNReal.coe_le_coe.2 hq
  rw [capacityAt,capacityAt,← Ioc_union_Ioc_eq_Ioc q.coe_nonneg h,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (P.integrable_sq _ _) (P.integrable_sq _ _)]

theorem balance (hd : Optimum (natural H) (endpoint H) P D) (hq : q ≤ 1)
    (h : Represents H D q U) (hm : Measurable U) :
    threshold (natural H) (endpoint H)*energy (displacement q U) =
      (∫ s in Ioc 0 (q:ℝ), P.h s^2) + (capacityAt P.h q-row H D q) := by
  have he := hd.total H (revealed H) (endpoint_ae H)
  have hg := energy_decomp (filtration H) q D
  rw [formula H h hm] at hg
  rw [← hg,mul_add] at he
  unfold row
  linarith only [capacity_split P hq,he]

theorem equality (hd : Optimum (natural H) (endpoint H) P D) (hq : q ≤ 1)
    (h : Represents H D q U) (hm : Measurable U)
    (he : row H D q = capacityAt P.h q) :
    threshold (natural H) (endpoint H)*energy (displacement q U) =
      ∫ s in Ioc 0 (q:ℝ), P.h s^2 := by
  rw [balance H hd hq h hm,he,sub_self,add_zero]

end RegularCapacity.Smoothing
end
