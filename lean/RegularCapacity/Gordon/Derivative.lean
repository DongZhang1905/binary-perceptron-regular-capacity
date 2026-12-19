import RegularCapacity.Gordon.Angle
import RegularCapacity.Gordon.Partial
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Differentiation of finite Gaussian expectations with a uniform integrable bound
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Gordon

open MeasureTheory Filter Topology Set
open ProbabilityTheory
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {P A : I → J → E} {b : I → J → ℝ} {t : ℝ}

def term (n : ℕ) (P A : I → J → E) (b : I → J → ℝ) (t : ℝ) (i : I) (j : J) (z : E) :=
  weight n (array P A b t z) i j * ⟪velocity (P i j) (A i j) t,z⟫

def bound (n : ℕ) (p a z : E) := ((n:ℝ)^2 * (‖p‖+‖a‖)) * ‖z‖

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem term_bound (n : ℕ) (i : I) (j : J) (z : E) :
    ‖term n P A b t i j z‖ ≤ bound n (P i j) (A i j) z := by
  obtain ⟨ha,hb⟩ := weight_range n (array P A b t z) i j
  rw [term,norm_mul,Real.norm_eq_abs,abs_of_nonneg ha,Real.norm_eq_abs,bound,mul_assoc]
  exact mul_le_mul hb ((abs_real_inner_le_norm _ z).trans
    (mul_le_mul_of_nonneg_right (velocity_le _ _ _) (norm_nonneg z)))
    (abs_nonneg _) (sq_nonneg _)

theorem bound_integrable (n : ℕ) (p a : E) :
    Integrable (bound n p a) (stdGaussian E) :=
  (IsGaussian.integrable_id (μ := stdGaussian E)).norm.const_mul _

theorem term_integrable (n : ℕ) (i : I) (j : J) :
    Integrable (term n P A b t i j) (stdGaussian E) := by
  refine (bound_integrable n (P i j) (A i j)).mono' ?_ (Eventually.of_forall (term_bound n i j))
  exact (((weight_cont n i j).comp (array_cont P A b t)).mul
    (continuous_const.inner continuous_id)).aestronglyMeasurable

theorem term_nonneg (h : Ordered P A) (ht : t ∈ Icc (0:ℝ) (Real.pi/2))
    (n : ℕ) (i : I) (j : J) : 0 ≤ ∫ z, term n P A b t i j z ∂stdGaussian E := by
  apply paired (velocity (P i j) (A i j) t) (g := fun z => weight n (array P A b t z) i j)
    (term_integrable n i j)
  exact fun z hz => weight_mono n i j (h.fixed i j z) (h.less ht i j z hz)

omit [DecidableEq I] [DecidableEq J] in
theorem score_integrable (n : ℕ) {X : E → I → J → ℝ} (hX : Continuous X) :
    Integrable (fun z => score n (X z)) (stdGaussian E) :=
  (integrable_const (1:ℝ)).mono' ((score_cont n).comp hX).aestronglyMeasurable
    (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (score_range n (X z)).1]
      exact (score_range n _).2)

theorem differentiate (n : ℕ) (P A : I → J → E) (b : I → J → ℝ) (t : ℝ) :
    HasDerivAt (fun r => ∫ z, score n (array P A b r z) ∂stdGaussian E)
      (∫ z, ∑ i, ∑ j, term n P A b t i j z ∂stdGaussian E) t := by
  have hi (r : ℝ) := score_integrable n (array_cont P A b r)
  have hj := integrable_finsetSum Finset.univ fun i _ =>
    integrable_finsetSum Finset.univ fun j _ =>
      term_integrable (P := P) (A := A) (b := b) (t := t) n i j
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r z => score n (array P A b r z))
    (F' := fun r z => ∑ i, ∑ j, term n P A b r i j z)
    univ_mem (Eventually.of_forall fun r => (hi r).aestronglyMeasurable) (hi t)
    hj.aestronglyMeasurable ?_ (integrable_finsetSum Finset.univ fun i _ =>
      integrable_finsetSum Finset.univ fun j _ => bound_integrable n (P i j) (A i j)) ?_).2
  · exact Eventually.of_forall fun z r _ => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun j _ => term_bound n i j z))
  exact Eventually.of_forall fun z r _ => score_deriv n
    (X := fun s => array P A b s z) (V := fun i j => ⟪velocity (P i j) (A i j) r,z⟫)
    (fun i j => array_deriv z i j)

end RegularCapacity.Gordon
end
