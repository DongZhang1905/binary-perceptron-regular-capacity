import RegularCapacity.Bridge.Exchange

/-!
# Predictors written in terms of half-interval increments
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Bridge

open MeasureTheory Filter Topology Set
open ProbabilityTheory Projection RegularCapacity.Positive
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}
variable {B : NNReal → Ω → ℝ}
open Brownian Tightness
variable (H : IsPreBrownianReal B μ) {s t r : NNReal}

def incView (s r t : NNReal) (ω : Ω) := (hist H s ω,delta H r t ω)

theorem inc_known (h : s ≤ r) : Measurable[info H r] (incView H s s r) :=
  ((hist_meas H s).mono (info_mono H h) le_rfl).prodMk (delta_known H h le_rfl)

theorem right_indep (h : r ≤ t) : IndepFun (hist H r) (delta H r t) μ := by
  have hi := (Brownian.indep H h).symm
  rw [info_eq] at hi
  exact hi

theorem recover_end (s r t : NNReal) :
    sees (ends H s t) ≤ sees (fun ω => (incView H s s r ω,delta H r t ω)) := by
  let f (ω : Ω) := (incView H s s r ω,delta H r t ω)
  have hm := sees_meas f
  have hx := ((measurable_pi_apply (⟨s,mem_Iic.mpr le_rfl⟩ : Iic s)).comp hm.fst.fst).add hm.fst.snd
  have he : Measurable[sees f] (obs H s + delta H s r + delta H r t) := hx.add hm.snd
  rw [show obs H s + delta H s r + delta H r t = obs H t by unfold delta; abel] at he
  exact (hm.fst.fst.prodMk he).comap_le

variable [IsProbabilityMeasure μ]
abbrev filtration := (natural H).past μ

theorem front {W : Lp ℝ 2 μ} (h : s ≤ r) (ht : r ≤ t)
    (hw : AEStronglyMeasurable[sees (ends H s t)] W μ) :
    AEStronglyMeasurable[sees (incView H s s r)] ((filtration H).predict r W) μ := by
  apply AEStronglyMeasurable.congr _ ((natural H).prediction r W).symm
  have hz := inc_known H h
  change AEStronglyMeasurable[sees (incView H s s r)] (μ[W | info H r]) μ
  rw [info_eq] at hz ⊢
  exact reduction (hist_is_measurable H r) (meas_delta H _ _) (right_indep H ht)
    hz ((Lp.memLp W).integrable (by norm_num)) (hw.mono (recover_end H s r t))

theorem back {W : Lp ℝ 2 μ} (h : s ≤ r) (ht : r ≤ t)
    (hw : AEStronglyMeasurable[sees (incView H s r t)] W μ) :
    (filtration H).predict r W ∈ (filtration H).space s := by
  apply mem_lpMeas_iff_aestronglyMeasurable.2
  apply AEStronglyMeasurable.congr _ ((natural H).prediction r W).symm
  have hz := (hist_meas H s).mono (info_mono H h) le_rfl
  change AEStronglyMeasurable[info H s] (μ[W | info H r]) μ
  rw [info_eq H r] at hz ⊢
  rw [info_eq H s]
  exact reduction (hist_is_measurable H r) (meas_delta H _ _) (right_indep H ht)
    hz ((Lp.memLp W).integrable (by norm_num)) hw

end RegularCapacity.Bridge
end
