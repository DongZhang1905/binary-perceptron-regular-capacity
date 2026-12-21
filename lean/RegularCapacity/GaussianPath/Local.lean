import RegularCapacity.GaussianPath.Gram

/-!
# Sublinear spectral bound for the time-integrated Gaussian Jacobian
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open ProbabilityTheory Obstruction Matrix Spectral
open scoped Real
universe u
variable (e : Experiment.{u}) {s t : ℝ}

theorem V_entry (e : Experiment.{u}) (w : Sample e) (j : Fin e.cols) (i : Index e) :
    Measurable (fun s => V e w s j i) := by
  have hx : Continuous (base e w) :=
    (continuous_const (y := √e.n)).smul (Motion.Y_cont Canonical.observations w)
  exact HeatSpace.entry e.lip (continuous_const.sub continuous_id).sqrt hx j i

theorem restricted (e : Experiment.{u}) (w : Sample e) {ν : Measure ℝ}
    (hν : ν ≤ volume.restrict (Ioo (0:ℝ) 1)) :
    SquareIntegrable ν (V e w) ∧ Bound (integratedGram ν (V e w)) ((e.L^2)^2) := by
  have h := controlled e w
  have hv := square_integrable h (V_entry e w)
  exact ⟨fun j => (hv j).mono_measure hν,
    Endpoint.gram_restrict hν hv (sq_nonneg _) (matrix_control h hv)⟩

theorem sublinear {a : ℝ} {X : ℕ → Experiment.{u}} (hr : Regime Gaussian.design a X) :
    Tendsto (fun i => (X i).L ^ 2 / (X i).n) atTop (𝓝 0) := by
  have ht := hr.slow.pow 2
  simp only [Experiment.ratio,div_pow,Real.sq_sqrt (Experiment.n_pos _).le,zero_pow
    (by decide : (2:ℕ) ≠ 0)] at ht
  exact ht

end RegularCapacity.GaussianPath
end
