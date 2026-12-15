import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# The one-dimensional heat kernel and the variance derivative
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Heat

open MeasureTheory Filter Topology Set
open ProbabilityTheory
open scoped Real
variable {t x y d L z u : ℝ} {f : ℝ → ℝ}

def k (t x y : ℝ) := (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-(y-x)^2/(2*t))
def kx (t x y : ℝ) := ((y-x)/t)*k t x y
def kxx (t x y : ℝ) := (((y-x)/t)^2-t⁻¹)*k t x y

theorem pdf (ht : 0 ≤ t) (x : ℝ) : k t x = gaussianPDFReal x t.toNNReal := by
  ext y
  rw [ProbabilityTheory.gaussianPDFReal,Real.coe_toNNReal _ ht,k]

theorem k_pos (ht : 0 < t) (x y : ℝ) : 0 < k t x y := by unfold k; positivity

theorem spatial (ht : 0 < t) (x y : ℝ) : HasDerivAt (fun u => k t u y) (kx t x y) x := by
  have h := ((((hasDerivAt_id' x).const_sub y).pow 2).neg.div_const (2*t)).exp.const_mul
    (Real.sqrt (2 * Real.pi * t))⁻¹
  convert h using 1 <;> try rfl
  unfold kx k
  simp only [Pi.neg_apply,Pi.pow_apply]
  field_simp
  ring

theorem spatial₂ (ht : 0 < t) (x y : ℝ) :
    HasDerivAt (fun u => kx t u y) (kxx t x y) x := by
  have h := (((hasDerivAt_id' x).const_sub y).div_const t).mul (spatial ht x y)
  convert h using 1 <;> try rfl
  unfold kxx kx
  ring

theorem temporal (ht : 0 < t) (x y : ℝ) :
    HasDerivAt (fun u => k u x y) (kxx t x y/2) t := by
  have hp : 0 < 2*Real.pi*t := by positivity
  have h := ((((hasDerivAt_id' t).const_mul (2*Real.pi)).sqrt hp.ne').inv
    (Real.sqrt_pos.2 hp).ne').mul
    (((hasDerivAt_const t (-(y-x)^2)).div ((hasDerivAt_id' t).const_mul 2) (by positivity)).exp)
  convert h using 1 <;> try rfl
  unfold kxx k
  simp only [Pi.div_apply,Pi.inv_apply]
  have he := Real.sq_sqrt hp.le
  generalize Real.sqrt (2*Real.pi*t) = r at *
  have h₀ : r ≠ 0 := ne_of_apply_ne (· ^ 2) (by rw [he];simpa using hp.ne')
  field_simp
  rw [he]
  ring

end RegularCapacity.Heat
end
