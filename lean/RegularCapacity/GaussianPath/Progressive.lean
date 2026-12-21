import RegularCapacity.GaussianPath.Response
import RegularCapacity.GaussianPath.Local

/-!
# Progressive measurability of the Jacobian on the closed time interval
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open ProbabilityTheory Obstruction Matrix Spectral
open scoped Real
universe u
variable (e : Experiment.{u}) {s t : ℝ}

abbrev Time := Icc (0:ℝ) 1

def state (t : Time) (w : Sample e) := (t.val,base e w t.val)

theorem metric : TopologicalSpace.PseudoMetrizableSpace e.Mat := by
  change TopologicalSpace.PseudoMetrizableSpace (Fin e.rows → Fin e.cols → ℝ)
  infer_instance

theorem progressive_state : IsStronglyProgressive (filtration e) (state e) := by
  let := countable_topology e
  let := metric e
  have ha : StronglyAdapted (filtration e) (state e) := by
    intro t
    have hp : Measurable[info e t.val] (past e t.val) := Measurable.of_comap_le le_rfl
    have hy : Measurable[info e t.val] (Y e t.val) := (read_meas e t.val).comp hp
    have hb : Measurable[info e t.val] (fun w => base e w t.val) :=
      (continuous_const_smul √e.n).measurable.comp hy
    exact (measurable_const (a := t.val)).stronglyMeasurable.prodMk hb.stronglyMeasurable
  apply ha.isStronglyProgressive_of_continuous
  intro w
  have hy : Continuous (fun t => Y e t w) := Motion.Y_cont Canonical.observations w
  exact continuous_subtype_val.prodMk ((continuous_const_smul √e.n).comp
    (hy.comp continuous_subtype_val))

theorem entry_at (j : Fin e.cols) (i : Index e) :
    Measurable (fun p : ℝ × e.Mat => HeatSpace.V e.n e.F √(1-p.1) p.2 j i) := by
  let := countable_topology e
  let W := HeatSpace.Space (Fin e.rows) (Fin e.cols)
  let c := fun p : ℝ × e.Mat => √(1-p.1)
  have hc : Continuous c := (continuous_const.sub continuous_fst).sqrt
  let q (w : (ℝ × e.Mat) × W) :=
    (w.2 i / c w.1) * HeatSpace.sample e.n e.F (c w.1) w.1.2 j w.2
  have hu : Continuous (fun w : (ℝ × e.Mat) × W => unflatten w.2.ofLp) :=
    HeatSpace.unflat_cont.comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)
  have hs : Continuous (fun w : (ℝ × e.Mat) × W =>
      HeatSpace.sample e.n e.F (c w.1) w.1.2 j w.2) :=
    (raw_continuous e.lip j).comp
      ((continuous_snd.comp continuous_fst).add ((hc.comp continuous_fst).smul hu))
  have hm : Measurable q :=
    (((PiLp.continuous_apply 2 _ i).comp continuous_snd).measurable.div
      (hc.comp continuous_fst).measurable).mul hs.measurable
  exact Bridge.meas_marginal (stdGaussian _) hm

theorem progressive (j : Fin e.cols) (i : Index e) :
    IsStronglyProgressive (filtration e) (fun t w => V e w t.val j i) := by
  let := countable_topology e
  let := metric e
  intro t
  have h := (progressive_state e t).measurable
  simpa only [Function.comp_def,state,V] using
    (entry_at e j i).stronglyMeasurable.comp_measurable h

end RegularCapacity.GaussianPath
end
