import RegularCapacity.GaussianPath.Increment
import RegularCapacity.GaussianPath.Martingale

/-!
# Identifying the future-increment response of the terminal output
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open ProbabilityTheory Obstruction Matrix Spectral
open scoped Real
universe u
variable (e : Experiment.{u}) {s t : ℝ}

def moment (s : ℝ) (j : Fin e.cols) (p : Index e) (w : Sample e) :=
  rawCoord e p (diff e s 1 w) * output e 1 w j

theorem moment_int (hs : s ∈ Icc (0:ℝ) 1) (j : Fin e.cols) (p : Index e) :
    Integrable (moment e s j p) (law e) :=
  (coord_int e p hs.1 hs.2).mul_bdd
    ((adapted e 1 j).mono (info_le e 1) le_rfl).aestronglyMeasurable
    (Eventually.of_forall fun w => bounded e 1 w j)

theorem moment_eq (s : ℝ) (j : Fin e.cols) (p : Index e) (w : Sample e) :
    product e s j p (past e s w,diff e s 1 w) = moment e s j p w := by
  simp only [product,moment,payoff_eq]

/-- On raw coordinates, the conditional mixed moment equals the
remaining physical time multiplied by the corresponding entry of V. -/
theorem response (hs : s ∈ Ico (0:ℝ) 1) (j : Fin e.cols) (p : Index e) :
    (law e)[moment e s j p | info e s] =ᵐ[law e] fun w => (1-s) * V e w s j p := by
  have hi : Integrable (fun w => product e s j p (past e s w,diff e s 1 w)) (law e) := by
    simp only [moment_eq]
    exact moment_int e ⟨hs.1,hs.2.le⟩ j p
  have h := Bridge.product_conditional (past_meas e s) (diff_meas e s 1)
    (independent e hs.2.le) (product_meas e s j p) hi
  simpa only [moment_eq,product_mean e hs,info] using h

theorem response_entry (hs : s ∈ Ico (0:ℝ) 1) (j : Fin e.cols) (p : Index e) :
    (fun w => V e w s j p) =ᵐ[law e]
      fun w => ((law e)[moment e s j p | info e s]) w / (1-s) := by
  filter_upwards [response e hs j p] with w hw
  rw [hw,mul_div_cancel_left₀ _ (sub_pos.2 hs.2).ne']

end RegularCapacity.GaussianPath
end
