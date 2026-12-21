import RegularCapacity.Splice.After

/-!
# Checking the total cost and all times before the switch
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Splice

open MeasureTheory Filter Topology Set
open ProbabilityTheory Stochastic Continuation Smoothing Bridge Projection
open RegularCapacity.Positive (endpoint)
open scoped Real
variable {Ξ : Type*} [n : MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
variable {B : NNReal → Ξ → ℝ} (H : IsPreBrownianReal B ν)
variable {q s t : NNReal} {a : ℝ} {f U : ℝ → ℝ}
variable (h : Prefix.Data a q f U)
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable (w : Witness μ a q f U)

theorem earlier (hq : 0 < (q:ℝ)) (ht : t ≤ q) :
    ∃ v, Earlier q t v := by
  have hn := div_nonneg t.coe_nonneg hq.le
  have hu := (div_le_one hq).mpr (NNReal.coe_le_coe.mpr ht)
  refine ⟨√(1-(t:ℝ)/q),Real.sqrt_nonneg _,Real.sqrt_le_one.mpr
    (sub_le_self _ hn),?_⟩
  rw [Real.sq_sqrt (sub_nonneg.2 hu),sub_sub_cancel,mul_div_cancel₀ _ hq.ne']

variable {P : Columns.Path} (ha : 0 < a) (hp : Supply P w.columns a q U)
include ha hp

theorem total :
    a * ‖row H h w‖^2 ≤ capacityAt P.h 0 := by
  rw [← energy_decomp (filtration H) q (row H h w),
    Smoothing.formula H (represents H h w) h.lipschitz.continuous.measurable,mul_add,
    Retiming.split_at P q.coe_nonneg h.range.2.le,add_comm]
  exact add_le_add hp.total (at_split H h w ha hp)

theorem before (ht : t ≤ q) :
    a * ‖(filtration H).residual t (row H h w)‖^2 ≤ capacityAt P.h t := by
  obtain ⟨v,hv⟩ := earlier h.range.1 ht
  have he := step_energy (filtration H) (NNReal.coe_le_coe.mpr ht) (row H h w)
  have hm := h.lipschitz.continuous.measurable
  rw [gain H ht hm (represents H h w),scaled hv hm] at he
  rw [Retiming.split_at P (NNReal.coe_le_coe.mpr ht) h.range.2.le,
    ← sub_add_cancel (‖(filtration H).residual t (row H h w)‖^2)
      (‖(filtration H).residual q (row H h w)‖^2),← he,mul_add]
  exact add_le_add (hp.before _ ⟨t.coe_nonneg,NNReal.coe_le_coe.mpr ht⟩ v ⟨hv.1,hv.2.1⟩ hv.2.2)
    (at_split H h w ha hp)

theorem all_times (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
    a * ‖(filtration H).residual r (row H h w)‖^2 ≤ capacityAt P.h r := by
  rcases le_total r (q:ℝ) with he|he
  · exact before H h w ha hp (t := ⟨r,hr.1⟩) (NNReal.coe_le_coe.mp he)
  obtain ⟨hl,hu⟩ := relative_mem h.range.2 (show r ∈ Icc (q:ℝ) 1 from ⟨he,hr.2⟩)
  let u : NNReal := ⟨relative q r,hl⟩
  have hs : u ≤ 1 := NNReal.coe_le_coe.mp hu
  have heq : ((anchor H h).clock u : ℝ) = r :=
    ((anchor H h).coe_clock u).trans (time_relative h.range.2 r)
  simpa only [heq] using later H h w ha hp hs

include h in
theorem accept : Remaining.Accept (RegularCapacity.Positive.natural H) (endpoint H) a P :=
  Remaining.accept_iff.mpr ⟨row H h w,terminal H h w,total H h w ha hp,all_times H h w ha hp⟩

end RegularCapacity.Splice
end
