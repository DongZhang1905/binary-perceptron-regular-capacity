import RegularCapacity.Bridge.Erase
import RegularCapacity.Brownian.Initial

/-!
# The exterior observations before and after a Brownian bridge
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

abbrev sees {β : Type*} [MeasurableSpace β] (X : Ω → β) :=
  MeasurableSpace.comap X inferInstance

omit m in
theorem sees_meas {β : Type*} [MeasurableSpace β] (X : Ω → β) : Measurable[sees X] X :=
  Measurable.of_comap_le le_rfl

def exterior (s t : NNReal) (ω : Ω) :=
  (hist H s ω,fun i : Ici t => obs H i ω)

def cut (s t r : NNReal) (ω : Ω) :=
  (hist H s ω,fun i : Ici t => obs H (min i.val r) ω)

def ends (s t : NNReal) (ω : Ω) := (hist H s ω,obs H t ω)

theorem exterior_meas (s t : NNReal) : Measurable (exterior H s t) :=
  ((hist_meas H s).mono (info_le H s) le_rfl).prodMk (Measurable.of_eval fun i => obs_meas H i)

theorem past_le (s t : NNReal) : info H s ≤ sees (exterior H s t) := by
  rw [info_eq]
  exact (sees_meas (exterior H s t)).fst.comap_le

theorem outside {i : NNReal} (hi : t ≤ i) (s : NNReal) :
    Measurable[sees (exterior H s t)] (obs H i) :=
  (measurable_pi_apply (⟨i,hi⟩ : Ici t)).comp (sees_meas (exterior H s t)).snd

theorem cut_le (s : NNReal) (h : t ≤ r) : sees (cut H s t r) ≤ sees (exterior H s t) := by
  apply Measurable.comap_le
  refine (sees_meas (exterior H s t)).fst.prodMk ?_
  exact @Measurable.of_eval Ω (Ici t) _ (sees (exterior H s t)) _
    (fun ω i => obs H (min i.val r) ω) fun i => outside H (le_min i.property h) s

theorem cut_known (h : s ≤ r) (t : NNReal) : Measurable[info H r] (cut H s t r) := by
  refine ((hist_meas H s).mono (info_mono H h) le_rfl).prodMk ?_
  exact @Measurable.of_eval Ω (Ici t) _ (info H r) _
    (fun ω i => obs H (min i.val r) ω) fun i => Brownian.known H (min_le_right _ _)

theorem cut_end (s t : NNReal) : sees (cut H s t t) ≤ sees (ends H s t) := by
  apply Measurable.comap_le
  refine (sees_meas (ends H s t)).fst.prodMk ?_
  refine @Measurable.of_eval Ω (Ici t) _ (sees (ends H s t)) _
    (fun ω i => obs H (min i.val t) ω) fun i => ?_
  rw [min_eq_right i.property]
  exact (sees_meas (ends H s t)).snd

def pair (s t r : NNReal) (ω : Ω) := (cut H s t r ω,future H r ω)

theorem rebuild (s : NNReal) (h : t ≤ r) :
    sees (exterior H s t) ≤ sees (pair H s t r) := by
  have hp := sees_meas (pair H s t r)
  apply Measurable.comap_le
  refine hp.fst.fst.prodMk ?_
  refine @Measurable.of_eval Ω (Ici t) _ (sees (pair H s t r)) _
    (fun ω i => obs H i ω) fun i => ?_
  rcases le_total i.val r with hi|hi
  · have hh := (measurable_pi_apply i).comp hp.fst.snd
    change Measurable[sees (pair H s t r)] (fun ω => obs H (min i.val r) ω) at hh
    rwa [min_eq_left hi] at hh
  · have hh := (measurable_pi_apply (⟨r,h⟩ : Ici t)).comp hp.fst.snd
    have hr : Measurable[sees (pair H s t r)] (obs H r) := by
      change Measurable[sees (pair H s t r)] (fun ω => obs H (min r r) ω) at hh
      rwa [min_self] at hh
    have hu := ((measurable_pi_apply (i.val-r)).comp hp.snd).add hr
    change Measurable[sees (pair H s t r)] ((obs H (r+(i.val-r))-obs H r)+obs H r) at hu
    rwa [add_tsub_cancel_of_le hi,sub_add_cancel] at hu

end RegularCapacity.Bridge
end
