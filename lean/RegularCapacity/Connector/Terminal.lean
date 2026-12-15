import RegularCapacity.Connector.Hidden

/-!
# Returning to the original output law, including any conditional randomness
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Connector

open MeasureTheory Filter Topology Set
open Columns Flow
open Smoothing (normal)
open scoped Real
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X G Y : Ω → ℝ} {M N : Law} {F : Signal} {p : ℝ → ℝ}
variable {s t C : ℝ} {q : ℝ × ℝ → ℝ}

def state (F : Signal) (X G : Ω → ℝ) (s : ℝ) := current F s ∘ axis X G s
def actual (Y : Ω → ℝ) (z : Ω × ℝ) := Y z.1

theorem Joint.couple (h : Joint μ X G Y M N) (hf : Predicts μ X G Y F)
    (hs : s ∈ Ico (0:ℝ) 1) :
    Couple (μ.prod normal) (state F X G s) (actual Y) ((path M F hs).state s) N := by
  have ha := h.axis_law (show s ∈ Icc (0:ℝ) 1 from ⟨hs.1,hs.2.le⟩)
  have hy : MeasurePreserving (actual Y) (μ.prod normal) N.μ :=
    h.output.comp measurePreserving_fst
  have hc : Bounded (μ.prod normal) (state F X G s) :=
    ⟨(state_meas F s).comp ha.measurable,Eventually.of_forall fun _ => F.unit hs.2 _⟩
  have ho := bounded_law hy
  refine ⟨hc,ho,fun p hp => ?_,fun p hp => Polarization.pull hy hp.aestronglyMeasurable,
    fun p hp => ?_⟩
  · rw [path_eval M F hs (right_mem_Icc.mpr hs.1) hp]
    exact Polarization.pull ha (hp.measurable.comp (state_meas F s)).aestronglyMeasurable
  obtain ⟨K,_,hb⟩ := within hp
  let q := p ∘ current F s
  have hm : Measurable q := hp.measurable.comp (state_meas F s)
  have he := h.average hf hs hm (C := K) (fun z => hb _ (F.unit hs.2 z))
  have hw := Polarization.pull ha (hm.mul (state_meas F s)).aestronglyMeasurable
  simp only [mul_sub]
  rw [integral_sub (hc.product hp ho.int) (hc.product hp hc.int),sub_eq_zero]
  exact he.trans hw.symm

theorem Joint.step (h : Joint μ X G Y M N) (hf : Predicts μ X G Y F)
    (hs : s ∈ Ico (0:ℝ) 1) :
    Step ((path M F hs).state s) N :=
  (h.couple hf hs).step

end RegularCapacity.Connector
end
