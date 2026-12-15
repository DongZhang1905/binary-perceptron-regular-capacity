import RegularCapacity.Heat.Contraction
import Mathlib.Analysis.Convex.Deriv

/-!
# Convexity and the sign of the second spatial derivative
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Heat

open MeasureTheory Filter Topology Set
open ProbabilityTheory
open scoped Real
variable {t x y d L z u : ℝ} {f : ℝ → ℝ}
open Smoothing (normal)

theorem convex (hf : LipschitzWith 1 f) (hc : ConvexOn ℝ univ f) (ht : 0 < t) :
    ConvexOn ℝ univ (conv k f t) := by
  refine ⟨convex_univ,fun x _ y _ a b ha hb hs => ?_⟩
  simp only [smul_eq_mul,normal_eq hf.continuous.measurable ht]
  have hx := integrable_normal hf x √t
  have hy := integrable_normal hf y √t
  rw [← integral_const_mul,← integral_const_mul,← integral_add (hx.const_mul a) (hy.const_mul b)]
  refine integral_mono (integrable_normal hf _ _) ((hx.const_mul a).add (hy.const_mul b)) fun g => ?_
  have h := hc.2 (mem_univ (x+√t*g)) (mem_univ (y+√t*g)) ha hb hs
  simp only [smul_eq_mul] at h
  rw [show a*(x+√t*g)+b*(y+√t*g) = a*x+b*y+√t*g by linear_combination √t*g*hs] at h
  exact h

theorem monotone (hf : LipschitzWith 1 f) (hc : ConvexOn ℝ univ f) (ht : 0 < t) :
    Monotone (conv kx f t) := by
  have h := first (of_lipschitz hf) ht
  intro x y hxy
  rw [← (h x).deriv,← (h y).deriv]
  exact (convex hf hc ht).monotoneOn_deriv (fun z _ => (h z).differentiableAt)
    (mem_univ _) (mem_univ _) hxy

theorem nonneg (hf : LipschitzWith 1 f) (hc : ConvexOn ℝ univ f) (ht : 0 < t) (x : ℝ) :
    0 ≤ conv kxx f t x := by
  rw [← (second (of_lipschitz hf) ht x).deriv]
  exact (monotone hf hc ht).deriv_nonneg

theorem jensen (hf : LipschitzWith 1 f) (hc : ConvexOn ℝ univ f) (ht : 0 < t) (x : ℝ) :
    f x ≤ conv k f t x := by
  rw [normal_eq hf.continuous.measurable ht]
  have h := hc.map_integral_le hf.continuous.continuousOn isClosed_univ (Eventually.of_forall
    fun g => mem_univ _) (normal_affine x √t) (integrable_normal hf x √t)
  have hi : Integrable (fun g : ℝ => g) normal := Smoothing.first
  rw [integral_add (integrable_const x) (hi.const_mul _),
    integral_const_mul,Smoothing.zero] at h
  simpa using h

end RegularCapacity.Heat
end
