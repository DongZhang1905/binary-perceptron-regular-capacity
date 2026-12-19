import RegularCapacity.Start.Odd

/-!
# Smooth odd monotone column maps before the switch
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Split

open MeasureTheory Filter Topology Set
open Columns Projection ProbabilityTheory Tightness RegularCapacity.Positive
open Bridge
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {B : NNReal → Ω → ℝ} {D : Lp ℝ 2 μ} {P : Columns.Path}
variable (H : IsPreBrownianReal B μ)
open Smoothing Retiming Slack
variable {q : NNReal} {U : ℝ → ℝ} {r t u : ℝ}
open Start
open scoped Real

structure Approx (P : Columns.Path) (t c : ℝ) (f : ℝ → ℝ) : Prop extends
    Smooth P t c f where
  mono : Monotone f
  odd : Function.Odd f

theorem local_stationary (hd : Optimum (natural H) (endpoint H) P D)
    (hi : Initial H D P q U) (hr : 0 ≤ r) (hrt : r < t) (ht : t < q) :
    Stationary P r t := by
  have hq : (q:ℝ) ≤ 1 := NNReal.coe_le_coe.2 hi.contact.lt.le
  exact stationary H hd hr hrt.le (ht.le.trans hq)
    fun _ hx => hi.contact.before _ ⟨hr.trans hx.1,hx.2.trans_lt ht⟩

theorem before (hd : Optimum (natural H) (endpoint H) P.symm D)
    (hi : Initial H D P.symm q U) (hr : 0 < r) (hrq : r < q) :
    ∃ f, Approx P.symm r (cost H q U) f := by
  obtain ⟨t,hrt,ht⟩ := exists_between hrq
  have hq : (q:ℝ) ≤ 1 := NNReal.coe_le_coe.2 hi.contact.lt.le
  have hs := local_stationary H hd hi le_rfl hr hrq
  obtain ⟨f,hf⟩ := Start.smooth hd.full hr hrt (ht.le.trans hq) hs
    (local_stationary H hd hi hr.le hrt ht) (local_stationary H hd hi le_rfl (hr.trans hrt) ht)
    hi.pos (floor H hd hi hr.le hrt ht)
  have hm := hf.mono hf.diff.continuous hd.full hr (hrq.le.trans hq) hs
  exact ⟨f,hf,hm,Start.odd hf.diff.continuous hm (M := P.state r) hf.law⟩

omit [IsProbabilityMeasure μ] in
theorem bounded_energy (hi : Initial H D P q U) {f : ℝ → ℝ}
    (hf : Approx P r (cost H q U) f) (hr₀ : 0 ≤ r) (hr : r ≤ q) :
    energy (deriv f) ≤ spent P 0 q / cost H q U := by
  have hq : (q:ℝ) ≤ 1 := NNReal.coe_le_coe.2 hi.contact.lt.le
  rw [le_div_iff₀ hi.pos]
  refine hf.estimate.trans ?_
  linarith only [split_at P hr₀ (hr.trans hq),
    split_at P q.coe_nonneg hq,split_at P hr hq,show 0 ≤ spent P r q by
      rw [← mass_sq];exact sq_nonneg _]

end RegularCapacity.Split
end
