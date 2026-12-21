import RegularCapacity.HeatSpace.Power
import RegularCapacity.Motion.Design
import RegularCapacity.Canonical.Paths
import RegularCapacity.Gaussian.Exclusion

/-!
# Canonical matrix Brownian observations and the output derivative
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open ProbabilityTheory Obstruction Matrix Spectral Remaining Projection
open scoped Real
universe u v f
variable {S : Type f} [MeasurableSpace S] {μ₀ : Measure S}
variable {F : Information S} {Z : Lp ℝ 2 μ₀} {a : ℝ}
variable {X : ℕ → Experiment.{u}}

abbrev Index (e : Experiment.{u}) := Fin e.rows × Fin e.cols
abbrev Sample (e : Experiment.{u}) := Index e → Canonical.Paths
abbrev law (e : Experiment.{u}) := Motion.copies (Index e) Canonical.law

def Y (e : Experiment.{u}) : ℝ → Sample e → e.Mat := Motion.Y Canonical.observations e.n

theorem endpoint (e : Experiment.{u}) (he : Gaussian.design e) :
    IdentDistrib e.D (Y e 1) e.μ (law e) :=
  Motion.endpoint_law Canonical.observations e.n_pos he

def base (e : Experiment.{u}) (ω : Sample e) (s : ℝ) := √e.n • Y e s ω
def V (e : Experiment.{u}) (ω : Sample e) (s : ℝ) : e.Diff :=
  HeatSpace.V e.n e.F √(1-s) (base e ω s)

theorem power (e : Experiment.{u}) (ω : Sample e) (y : Fin e.cols → ℝ) :
    Measurable fun s => energy ((V e ω s)ᵀ *ᵥ y) := by
  have hx : Continuous (base e ω) :=
    (continuous_const (y := √e.n)).smul (Motion.Y_cont Canonical.observations ω)
  exact HeatSpace.power e.lip (continuous_const.sub continuous_id).sqrt hx y

theorem jacobian (e : Experiment.{u}) (ω : Sample e) {s : ℝ} (hs : s < 1) :
    JacobianAt (average (law e) (fun ω' => (√(1-s)*√e.n) • Y e 1 ω') e.n e.F)
      (base e ω s) (V e ω s) :=
  HeatSpace.jacobian (Motion.endpoint_entries Canonical.observations e.n_pos) e.lip
    (Real.sqrt_pos.2 (sub_pos.2 hs)) _

theorem controlled (e : Experiment.{u}) (ω : Sample e) : Controlled (V e ω) e.L := by
  refine controlled_of_average (μ := law e) e.n_pos e.nonneg e.lip
    (fun y => (power e ω y).aestronglyMeasurable)
    (D := fun s ω' => (√(1-s)*√e.n) • Y e 1 ω') (X := base e ω) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  exact ⟨(continuous_const_smul _).measurable.comp (Motion.Y_meas Canonical.observations 1),
    jacobian e ω hs.2⟩

theorem vanishes (hr : Regime Gaussian.design a X) (ω : ∀ i, Sample (X i)) :
    Tendsto (fun i => bracket (V (X i) (ω i))/(X i).n) atTop (𝓝 0) := by
  have ht : Tendsto (fun i => (X i).ratio^2) atTop (𝓝 0) := by simpa using hr.slow.pow 2
  refine squeeze_zero_norm (fun i => ?_) ht
  rw [Real.norm_eq_abs]
  exact scaled_bracket (X i).n_pos (controlled _ _)

end RegularCapacity.GaussianPath
end
