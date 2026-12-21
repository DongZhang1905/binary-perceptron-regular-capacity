import RegularCapacity.GaussianPath.Condition
import RegularCapacity.HeatSpace.Mixed

/-!
# Conditional first moments of future Brownian coordinates
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open ProbabilityTheory Obstruction Matrix Spectral
open scoped Real
universe u
variable (e : Experiment.{u}) {s t : ℝ}

def rawCoord (p : Index e) (A : e.Mat) := √e.n * A p.1 p.2

theorem coord_cont (p : Index e) : Continuous (rawCoord e p) :=
  continuous_const.mul (continuous_id.matrix_elem _ _)

theorem coord_int (p : Index e) (hs : 0 ≤ s) (hst : s ≤ t) :
    Integrable (fun w => rawCoord e p (diff e s t w)) (law e) := by
  have ha : Gaussian.Entries (law e) (Y e 1) e.n :=
    Motion.endpoint_entries Canonical.observations e.n_pos
  have hi := (ha.standard.law p).hasGaussianLaw.integrable.const_mul √(t-s)
  have he := (diff_law e hs hst).comp (coord_cont e p).measurable
  apply he.integrable_iff.mpr
  refine hi.congr (Eventually.of_forall fun w => ?_)
  change √(t-s) * (√e.n * Y e 1 w p.1 p.2) = √e.n * (√(t-s) * Y e 1 w p.1 p.2)
  ring

def product (s : ℝ) (j : Fin e.cols) (p : Index e) (z : History e s × e.Mat) :=
  rawCoord e p z.2 * payoff e s j z

theorem product_meas (s : ℝ) (j : Fin e.cols) (p : Index e) : Measurable (product e s j p) :=
  ((coord_cont e p).measurable.comp measurable_snd).mul (payoff_meas e s j)

theorem product_mean (hs : s ∈ Ico (0:ℝ) 1) (j : Fin e.cols) (p : Index e) (w : Sample e) :
    Bridge.marginal ((law e).map (diff e s 1)) (product e s j p) (past e s w) =
      (1-s) * V e w s j p := by
  have hm : Measurable (fun z => product e s j p (past e s w,z)) :=
    (product_meas e s j p).comp (measurable_const.prodMk measurable_id)
  have hd := diff_law e hs.1 hs.2.le
  rw [Bridge.marginal,hd.map_eq,integral_map hd.aemeasurable_snd hm.aestronglyMeasurable]
  have ha : Gaussian.Entries (law e) (Y e 1) e.n :=
    Motion.endpoint_entries Canonical.observations e.n_pos
  have h := HeatSpace.mixed ha e.lip (Real.sqrt_pos.2 (sub_pos.2 hs.2)) (base e w s) j p
  rw [Real.sq_sqrt (sub_nonneg.2 hs.2.le)] at h
  refine Eq.trans ?_ h
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [product,payoff,read_past,rawCoord,Matrix.smul_apply,smul_eq_mul,
    smul_add,← mul_smul,mul_comm √e.n,base,mul_assoc]

end RegularCapacity.GaussianPath
end
