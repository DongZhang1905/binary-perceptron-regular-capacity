import RegularCapacity.Gordon.Objective

/-!
# The exact strict-to-weak min-max inequality used in the spectral bound
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Gordon

open MeasureTheory Filter Topology Set
open ProbabilityTheory Spectral Matrix
open scoped RealInnerProductSpace Real
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

open Gaussian
variable [DecidableEq κ]

theorem aux_cont (n t : ℝ) (B : κ → ℝ) (r w : ι → ℝ) :
    Continuous (fun p : Space ι κ × UnitVec κ =>
      auxiliary n t B r (g n p.1) (h n p.1) p.2 w) := by
  have hx : Continuous (fun p : Space ι κ × UnitVec κ => rootMat B *ᵥ (p.2 : κ → ℝ)) :=
    continuous_const.matrix_mulVec (continuous_subtype_val.comp continuous_snd)
  have hg : Continuous (fun z : Space ι κ => first z) :=
    continuous_pi fun i => PiLp.continuous_apply _ _ _
  have hh : Continuous (fun z : Space ι κ => second z) :=
    continuous_pi fun j => PiLp.continuous_apply _ _ _
  have hc := continuous_energy.comp hx
  have h₁ : Continuous (fun p : Space ι κ × UnitVec κ => g n p.1 ⬝ᵥ w) :=
    ((hg.const_smul (√n)⁻¹).comp continuous_fst).dotProduct continuous_const
  have h₂ : Continuous (fun p : Space ι κ × UnitVec κ => h n p.1 ⬝ᵥ rootMat B *ᵥ (p.2 : κ → ℝ)) :=
    ((hh.const_smul (√n)⁻¹).comp continuous_fst).dotProduct hx
  exact (((continuous_const.sub (continuous_const.mul hc)).add
    ((continuous_const.mul hc.sqrt).mul h₁)).add (continuous_const.mul h₂)).sub continuous_const

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {M : Ω → Matrix ι κ ℝ} {n : ℝ}

/-- No regularity or support assumptions on the two deterministic weight arrays are needed. -/
theorem matrix_comparison (hm : Entries μ M n) (hn : 0 < n)
    (K t u : ℝ) (B : κ → ℝ) (r : ι → ℝ) :
    GordonComparison μ M (stdGaussian (Space ι κ)) (g n) (h n) n K t u B r := by
  classical
  let _ := unit_compact κ
  let x := fun v : UnitVec κ => rootMat B *ᵥ (v : κ → ℝ)
  let w := fun y : Tests (tilt r t) K => (y : ι → ℝ)
  let b := fun v y => shift n t u r (x v) (w y)
  let X := fun d v y => raw n t u r d (x v) (w y)
  have hc (y : Tests (tilt r t) K) : Continuous (fun p : Space ι κ × UnitVec κ =>
      ⟪(2/√n) • right (x p.2) (w y),p.1⟫ + b p.2 y) := by
    simp only [x,b,as_auxiliary]
    exact (aux_cont n t B r (w y)).sub continuous_const
  have he := compare (X := X) (ordered x w (2/√n)) b (pi_law hm.standard) data_law
    (fun v y => continuous_raw n t u r (x v) (w y)) (axis ι κ) data_flip
    (fun z hz v y => left_le r z (by rwa [axis_inner] at hz) (x v) (w y)) hc
  unfold GordonComparison
  refine le_trans (measureReal_mono ?_) (he.trans (mul_le_mul_of_nonneg_left
    (measureReal_mono ?_) (by norm_num)))
  · rintro ω ⟨v,hv,hw⟩
    refine ⟨⟨v,hv⟩,fun y => ?_⟩
    exact (as_primary hn t u B r (M ω) v (w y)).trans_lt (sub_neg.mpr (hw (w y) y.property))
  rintro z ⟨v,hv⟩
  refine ⟨v,v.property,fun w' hw' => sub_nonpos.mp ?_⟩
  exact (as_auxiliary n t u B r z v w').symm.trans_le (hv ⟨w',hw'⟩)

theorem minmax (hm : Entries μ M n) (hn : 0 < n) :
    MinMax μ M (stdGaussian (Space ι κ)) (g n) (h n) n :=
  fun η _ B r _ t _ => matrix_comparison hm hn (trialBudget η) t (gordonGap η/2) B r

end RegularCapacity.Gordon
end
