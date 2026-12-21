import RegularCapacity.GaussianPath.Output

/-!
# Conditioning on all past matrix observations
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open ProbabilityTheory Obstruction Matrix Spectral
open scoped Real
universe u
variable (e : Experiment.{u}) {s t : ℝ}

def payoff (s : ℝ) (j : Fin e.cols) (p : History e s × e.Mat) :=
  raw e.n e.F (√e.n • (read e s p.1 + p.2)) j

theorem payoff_meas (s : ℝ) (j : Fin e.cols) : Measurable (payoff e s j) := by
  let := countable_topology e
  have hc : Continuous (fun p : e.Mat × e.Mat => √e.n • (p.1 + p.2)) :=
    (continuous_const_smul √e.n).comp (continuous_fst.add continuous_snd)
  have hm : Measurable (fun p : History e s × e.Mat => (read e s p.1,p.2)) :=
    ((read_meas e s).comp measurable_fst).prodMk measurable_snd
  unfold payoff
  simpa only [Function.comp_def,Experiment.n] using ((raw_continuous e.lip j).comp hc).measurable.comp hm

theorem payoff_eq (s : ℝ) (j : Fin e.cols) (w : Sample e) :
    payoff e s j (past e s w,diff e s 1 w) = output e 1 w j := by
  rw [payoff,read_past,diff,add_sub_cancel,terminal,raw,
    inv_smul_smul₀ (Real.sqrt_pos.2 e.n_pos).ne']

theorem mean_eq (hs : s ∈ Icc (0:ℝ) 1) (j : Fin e.cols) (w : Sample e) :
    Bridge.marginal ((law e).map (diff e s 1)) (payoff e s j) (past e s w) =
      output e s w j := by
  have hm : Measurable (fun z => payoff e s j (past e s w,z)) :=
    (payoff_meas e s j).comp (measurable_const.prodMk measurable_id)
  rw [Bridge.marginal,(diff_law e hs.1 hs.2).map_eq,
    integral_map ((diff_law e hs.1 hs.2).aemeasurable_snd) hm.aestronglyMeasurable]
  simp only [payoff,read_past,output,value]

theorem conditional (hs : s ∈ Icc (0:ℝ) 1) (j : Fin e.cols) :
    (law e)[fun w => output e 1 w j | info e s] =ᵐ[law e] fun w => output e s w j := by
  have hi : Integrable (fun w => payoff e s j (past e s w,diff e s 1 w)) (law e) :=
    Flow.integ ((payoff_meas e s j).comp ((past_meas e s).prodMk (diff_meas e s 1)))
      (fun _ => by rw [Real.norm_eq_abs]; exact cube _ _)
  have h := Bridge.product_conditional (past_meas e s) (diff_meas e s 1)
    (independent e hs.2) (payoff_meas e s j) hi
  simpa only [payoff_eq,mean_eq e hs,info] using h

end RegularCapacity.GaussianPath
end
