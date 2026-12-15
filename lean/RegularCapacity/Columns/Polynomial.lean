import RegularCapacity.Columns.Equation
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Twice differentiable tests determine convergence in the box

Polynomial approximation is uniform over all probability laws
supported by the column box.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Columns

open MeasureTheory Filter Topology Set
open Endpoint

def Test.polynomial (p : Polynomial ℝ) : Test where
  f x := p.eval x
  d x := p.derivative.eval x
  dd x := p.derivative.derivative.eval x
  first := p.hasDerivAt
  second := p.derivative.hasDerivAt
  continuous := p.derivative.derivative.continuous

theorem approximate {f : ℝ → ℝ} (hf : Continuous f) {ε : ℝ} (he : 0 < ε) :
    ∃ T : Test, ∀ M : Law, dist (M.eval T.f) (M.eval f) ≤ ε := by
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 f hf.continuousOn ε he
  refine ⟨Test.polynomial p,?_⟩
  intro M
  rw [dist_eq_norm,Law.eval,Law.eval,← integral_sub (M.integrable (Test.polynomial p).cont)
    (M.integrable hf)]
  have h : ∀ᵐ x ∂M.μ, ‖p.eval x-f x‖ ≤ ε := by
    filter_upwards [M.support] with x hx
    exact (hp x hx).le
  simpa [Measure.real,Test.polynomial] using norm_integral_le_of_norm_le_const h

theorem extend_tests {X : Type*} {l : Filter X} {M : X → Law} {N : Law}
    (h : ∀ T : Test, Tendsto (fun i => (M i).eval T.f) l (𝓝 (N.eval T.f)))
    {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun i => (M i).eval f) l (𝓝 (N.eval f)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨T,hT⟩ := approximate hf (show 0 < ε/3 by positivity)
  filter_upwards [Metric.tendsto_nhds.mp (h T) (ε/3) (by positivity)] with i hi
  apply lt_of_le_of_lt (dist_triangle _ ((M i).eval T.f) _)
  apply lt_of_le_of_lt (add_le_add le_rfl (dist_triangle _ (N.eval T.f) _))
  rw [dist_comm ((M i).eval f)]
  linarith [hT (M i),hT N]
end RegularCapacity.Columns
end
