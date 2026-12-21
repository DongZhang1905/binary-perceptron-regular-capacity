import RegularCapacity.GaussianPath.Process

/-!
# Matrix increments independent of the full coordinate history
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open ProbabilityTheory Obstruction Matrix Spectral
open scoped Real
universe u
variable (e : Experiment.{u}) {s t : ℝ}

abbrev History (e : Experiment.{u}) (s : ℝ) := Index e → Iic s.toNNReal → ℝ

def past (s : ℝ) : Sample e → History e s :=
  Motion.collect (Index e) (fun z u => IsPreBrownianReal.mk Canonical.coord Canonical.observations u.val z)

theorem past_meas (s : ℝ) : Measurable (past e s) :=
  Motion.measurable_collect _ (Measurable.of_eval fun u : Iic s.toNNReal => Canonical.observations.measurable_mk u.val)

abbrev info (s : ℝ) : MeasurableSpace (Sample e) := MeasurableSpace.comap (past e s) inferInstance

theorem info_le (s : ℝ) : info e s ≤ (inferInstance : MeasurableSpace (Sample e)) := (past_meas e s).comap_le

theorem info_mono (hst : s ≤ t) : info e s ≤ info e t := by
  let f : History e t → History e s :=
    fun x i u => x i ⟨u.val,u.property.trans (Real.toNNReal_mono hst)⟩
  have hf : Measurable f := Measurable.of_eval fun i =>
    Measurable.of_eval fun u => (measurable_pi_apply _).comp (measurable_pi_apply _)
  have ht : Measurable[info e t] (past e t) := Measurable.of_comap_le le_rfl
  exact (hf.comp ht).comap_le

def read (s : ℝ) (x : History e s) : e.Mat :=
  Motion.pack e.n (fun i => x i ⟨s.toNNReal,mem_Iic.mpr le_rfl⟩)

theorem read_meas (s : ℝ) : Measurable (read e s) := by
  have hm : Measurable (fun w : History e s => fun i => w i ⟨s.toNNReal,mem_Iic.mpr le_rfl⟩) :=
    Measurable.of_eval fun i => (measurable_pi_apply _).comp (measurable_pi_apply i)
  exact (Motion.pack_cont e.n).measurable.comp hm

theorem read_past (s : ℝ) (ω : Sample e) : read e s (past e s ω) = Y e s ω := rfl

def diff (s t : ℝ) (ω : Sample e) := Y e t ω - Y e s ω

theorem obs_meas (s : ℝ) : Measurable (Y e s) := Motion.Y_meas Canonical.observations _

theorem countable_topology : SecondCountableTopology e.Mat := by
  change SecondCountableTopology (Fin e.rows → Fin e.cols → ℝ)
  infer_instance

theorem diff_meas (s t : ℝ) : Measurable (diff e s t) := by
  let := countable_topology e
  exact (continuous_fst.sub continuous_snd : Continuous (fun z : e.Mat × e.Mat =>
    z.1 - z.2)).measurable.comp ((obs_meas e t).prodMk (obs_meas e s))

theorem independent (hst : s ≤ t) : IndepFun (past e s) (diff e s t) (law e) := by
  let f := fun z (u : Iic s.toNNReal) => IsPreBrownianReal.mk Canonical.coord Canonical.observations u.val z
  let g := fun z => Motion.X Canonical.observations t z - Motion.X Canonical.observations s z
  have hf : Measurable f := Measurable.of_eval fun u : Iic s.toNNReal => Canonical.observations.measurable_mk u.val
  have hg : Measurable g := (Motion.measurable Canonical.observations t).sub
    (Motion.measurable Canonical.observations s)
  have hi : IndepFun f g Canonical.law := by
    have hs := ((Motion.process Canonical.observations).indepFun_shift s.toNNReal).symm.comp
      measurable_id (measurable_pi_apply (t.toNNReal - s.toNNReal))
    simp only [Function.comp_def,add_tsub_cancel_of_le (Real.toNNReal_mono hst)] at hs
    exact hs
  change IndepFun _ (increment (Y e) s t) _
  unfold Y
  rw [Motion.Y_diff]
  exact (Motion.collect_indep (Index e) hf hg hi).comp measurable_id (Motion.pack_cont _).measurable

theorem diff_law (hs : 0 ≤ s) (hst : s ≤ t) :
    IdentDistrib (diff e s t) (fun ω => √(t-s) • Y e 1 ω) (law e) (law e) := by
  have h := Motion.Y_law (ι := Fin e.rows) (κ := Fin e.cols) (n := e.n)
    Canonical.observations hs hst
  simp only [normalized,Real.sqrt_one,inv_one,one_smul] at h
  exact h

end RegularCapacity.GaussianPath
end
