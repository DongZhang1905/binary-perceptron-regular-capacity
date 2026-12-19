import RegularCapacity.Gordon.Derivative

/-!
# One-sided comparison for finite arrays, including degenerate Gaussians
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

theorem compare_smooth (h : Ordered P A) (b : I → J → ℝ) (n : ℕ) :
    (∫ z, score n (fun i j => ⟪A i j,z⟫ + b i j) ∂stdGaussian E) ≤
      ∫ z, score n (fun i j => ⟪P i j,z⟫ + b i j) ∂stdGaussian E := by
  have hm : MonotoneOn (fun t => ∫ z, score n (array P A b t z) ∂stdGaussian E)
      (Icc (0:ℝ) (Real.pi/2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun r _ => (differentiate n P A b r).continuousAt.continuousWithinAt)
      (fun r _ => (differentiate n P A b r).differentiableAt.differentiableWithinAt) ?_
    intro r hr
    have hi (i : I) (j : J) := term_integrable (P := P) (A := A) (b := b) (t := r) n i j
    rw [(differentiate n P A b r).deriv,integral_finsetSum _ (fun i _ =>
      integrable_finsetSum _ (fun j _ => hi i j))]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [integral_finsetSum _ (fun j _ => hi i j)]
    exact Finset.sum_nonneg fun j _ => term_nonneg h (interior_subset hr) n i j
  have hp := Real.pi_div_two_pos.le
  have hz : array P A b 0 = fun z i j => ⟪A i j,z⟫ + b i j := by
    funext z i j
    simp [array,mix]
  have he : array P A b (Real.pi/2) = fun z i j => ⟪P i j,z⟫ + b i j := by
    funext z i j
    simp [array,mix]
  have hc := hm (left_mem_Icc.mpr hp) (right_mem_Icc.mpr hp) hp
  simpa only [hz,he] using hc

def bad {Ω V W : Type*} (X : Ω → V → W → ℝ) := {z | ∃ i, ∀ j, X z i j < 0}

theorem bad_open {Ω V W : Type*} [TopologicalSpace Ω] [Finite W] {X : Ω → V → W → ℝ}
    (h : ∀ i j, Continuous (fun z => X z i j)) : IsOpen (bad X) := by
  simp only [bad,ofPred_exists,ofPred_forall]
  exact isOpen_iUnion fun i => isOpen_iInter_of_finite fun j =>
    isOpen_lt (h i j) continuous_const

omit [DecidableEq I] [DecidableEq J] in
theorem expectation_limit {X : E → I → J → ℝ} (hX : Continuous X) :
    Tendsto (fun n => ∫ z, score n (X z) ∂stdGaussian E) atTop
      (𝓝 (1 - (stdGaussian E).real (bad X))) := by
  classical
  have hm := (bad_open (X := X) (fun i j =>
    (continuous_apply j).comp ((continuous_apply i).comp hX))).measurableSet
  rw [← probReal_univ (μ := stdGaussian E),← measureReal_compl hm,← integral_indicator_one hm.compl]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    (fun n => (score_integrable n hX).aestronglyMeasurable) (integrable_const _) ?_ ?_
  · exact fun n => Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (score_range n (X z)).1]
      exact (score_range n _).2
  refine Eventually.of_forall fun z => ?_
  convert score_limit (X z) using 2
  by_cases h : ∃ i, ∀ j, X z i j < 0 <;> simp [indicator,bad,h]

omit [DecidableEq I] [DecidableEq J] in
theorem finite (h : Ordered P A) (b : I → J → ℝ) :
    (stdGaussian E).real (bad fun z i j => ⟪P i j,z⟫ + b i j) ≤
      (stdGaussian E).real (bad fun z i j => ⟪A i j,z⟫ + b i j) := by
  classical
  have hc (C : I → J → E) : Continuous (fun z => fun i j => ⟪C i j,z⟫ + b i j) := by
    exact continuous_pi fun i => continuous_pi fun j =>
      (continuous_const.inner continuous_id).add continuous_const
  have hle := le_of_tendsto_of_tendsto (expectation_limit (hc A)) (expectation_limit (hc P))
    (Eventually.of_forall (compare_smooth h b))
  exact (sub_le_sub_iff_left _).mp hle

end RegularCapacity.Gordon
end
