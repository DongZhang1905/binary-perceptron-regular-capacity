import RegularCapacity.GaussianPath.History

/-!
# The bounded continuous Gaussian average up to the terminal time
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open ProbabilityTheory Obstruction Matrix Spectral
open scoped Real
universe u
variable (e : Experiment.{u}) {s t : ℝ}

def value (s : ℝ) (A : e.Mat) (j : Fin e.cols) :=
  ∫ w, raw e.n e.F (√e.n • (A + √(1-s) • Y e 1 w)) j ∂law e

def output (s : ℝ) (w : Sample e) (j : Fin e.cols) := value e s (Y e s w) j

theorem value_eq (s : ℝ) (A : e.Mat) (j : Fin e.cols) :
    value e s A j =
      average (law e) (fun w => (√(1-s)*√e.n) • Y e 1 w) e.n e.F (√e.n • A) j := by
  simp only [value,Obstruction.average,smul_add,← mul_smul,mul_comm √e.n]

theorem cont_value (j : Fin e.cols) :
    Continuous (fun p : ℝ × e.Mat => value e p.1 p.2 j) := by
  let := countable_topology e
  unfold value
  apply continuous_of_dominated (bound := fun _ => 1)
  · intro p
    have hc : Continuous (fun A : e.Mat => √e.n • (p.2 + √(1-p.1) • A)) :=
      (continuous_const_smul √e.n).comp ((continuous_const (y := p.2)).add
        (continuous_const_smul √(1-p.1) : Continuous (fun A : e.Mat => √(1-p.1) • A)))
    exact (((raw_continuous e.lip j).comp hc).measurable.comp (obs_meas e 1)).aestronglyMeasurable
  · intro p
    exact Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact cube _ _
  · exact integrable_const _
  refine Eventually.of_forall fun w => ?_
  exact (raw_continuous e.lip j).comp ((continuous_const_smul √e.n).comp
    (continuous_snd.add ((continuous_const.sub continuous_fst).sqrt.smul continuous_const)))

theorem bounded (s : ℝ) (w : Sample e) (j : Fin e.cols) : ‖output e s w j‖ ≤ 1 := by
  unfold output value
  exact norm_integral_le_of_norm_le_const (C := 1) (by
    exact Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact cube _ _) |>.trans (by simp)

theorem adapted (s : ℝ) (j : Fin e.cols) :
    Measurable[info e s] (fun w => output e s w j) := by
  let := countable_topology e
  have hp : Measurable[info e s] (past e s) := Measurable.of_comap_le le_rfl
  have hy : Measurable[info e s] (Y e s) := (read_meas e s).comp hp
  have hm : Measurable[info e s] (fun w => (s,Y e s w)) := measurable_const.prodMk hy
  simpa only [Function.comp_def,output] using (cont_value e j).measurable.comp hm

theorem continuous (w : Sample e) (j : Fin e.cols) :
    Continuous fun s => output e s w j := by
  have hy : Continuous (fun s => Y e s w) := Motion.Y_cont Canonical.observations w
  have hm : Continuous (fun s => (s,Y e s w)) := continuous_id.prodMk hy
  simpa only [Function.comp_def,output] using (cont_value e j).comp hm

theorem terminal (w : Sample e) : output e 1 w = clip (e.F (Y e 1 w)) := by
  ext j
  simp [output,value,raw,inv_smul_smul₀ (Real.sqrt_pos.2 e.n_pos).ne']

end RegularCapacity.GaussianPath
end
