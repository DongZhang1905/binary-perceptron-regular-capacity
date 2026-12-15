import RegularCapacity.Bridge.Removal

/-!
# Exchangeability of adjacent equal Brownian increments conditional on the past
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


def delta (s t : NNReal) := obs H t - obs H s

theorem meas_delta (s t : NNReal) : Measurable (delta H s t) :=
  (obs_meas H _).sub (obs_meas H _)

theorem delta_known (h : s ≤ r) (ht : t ≤ r) : Measurable[info H r] (delta H s t) :=
  (Brownian.known H ht).sub (Brownian.known H h)

theorem after_after (h : s ≤ r) (ht : r ≤ t) :
    Measurable[sees (future H s)] (delta H r t) := by
  have he : delta H r t = (obs H t-obs H s)-(obs H r-obs H s) := by unfold delta; abel
  rw [he]
  exact (after H (h.trans ht)).sub (after H h)

theorem hist_indep (h : s ≤ r) (ht : r ≤ t) :
    IndepFun (hist H s) (fun ω => (delta H s r ω,delta H r t ω)) μ ∧
    IndepFun (hist H s) (fun ω => (delta H r t ω,delta H s r ω)) μ := by
  have hh := (future_indep H s).symm
  rw [info_eq] at hh
  exact ⟨indep_of_indep_of_le_right hh ((after H h).prodMk (after_after H h ht)).comap_le,
    indep_of_indep_of_le_right hh ((after_after H h ht).prodMk (after H h)).comap_le⟩

theorem delta_indep (h : s ≤ r) (ht : r ≤ t) :
    IndepFun (delta H s r) (delta H r t) μ :=
  indep_of_indep_of_le_left (Brownian.indep H ht).symm
    (delta_known H h le_rfl).comap_le

theorem delta_law
    (he : (r:ℝ)-s = (t:ℝ)-r) :
    IdentDistrib (delta H s r) (delta H r t) μ μ := by
  have ha : nndist (r:ℝ) s = nndist (t:ℝ) r := by
    rw [Real.nndist_eq,Real.nndist_eq,he]
  have hx : HasLaw (delta H s r) (gaussianReal 0 (nndist (r:ℝ) s)) μ := (motion H).hasLaw_sub r s
  have hy : HasLaw (delta H r t) (gaussianReal 0 (nndist (t:ℝ) r)) μ := (motion H).hasLaw_sub t r
  rw [ha] at hx
  exact hx.identDistrib hy

def triple (s r t : NNReal) (ω : Ω) := (hist H s ω,delta H s r ω,delta H r t ω)

variable [IsProbabilityMeasure μ]

theorem exchange (h : s ≤ r) (ht : r ≤ t)
    (he : (r:ℝ)-s = (t:ℝ)-r) :
    IdentDistrib (triple H s r t)
      (fun ω => (hist H s ω,delta H r t ω,delta H s r ω)) μ μ := by
  obtain ⟨ha,hb⟩ := hist_indep H h ht
  have hm := (hist_is_measurable H s).aemeasurable (μ := μ)
  have hx := meas_delta H s r
  have hy := meas_delta H r t
  have hxy := (hx.prodMk hy).aemeasurable (μ := μ)
  have hyx := (hy.prodMk hx).aemeasurable (μ := μ)
  have hi := delta_indep H h ht
  refine ⟨hm.prodMk hxy,hm.prodMk hyx,?_⟩
  unfold triple
  rw [ha.map_prod_eq_prod_map_map hm hxy,hb.map_prod_eq_prod_map_map hm hyx,
    hi.map_prod_eq_prod_map_map hx.aemeasurable hy.aemeasurable,
    hi.symm.map_prod_eq_prod_map_map hy.aemeasurable hx.aemeasurable,
    (delta_law H he).map_eq]

end RegularCapacity.Bridge
end
