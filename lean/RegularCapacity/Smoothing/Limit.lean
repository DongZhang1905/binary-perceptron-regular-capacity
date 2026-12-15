import RegularCapacity.Smoothing.Centered

/-!
# The endpoint derivative of Gaussian prediction variance
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Smoothing

open MeasureTheory Filter Topology Set
open ProbabilityTheory Projection Bridge Polarization
variable {x y s t q v : ℝ} {f g U : ℝ → ℝ}
variable {K : NNReal}

def major (K : NNReal) (z : ℝ × ℝ) :=
  ((K:ℝ)*|z.2| + ∫ y, (K:ℝ)*|y| ∂normal)^2

theorem major_integrable (K : NNReal) : Integrable (major K) (normal.prod normal) := by
  have h : MemLp (fun y : ℝ => (K:ℝ)*|y| + ∫ z, (K:ℝ)*|z| ∂normal) 2 normal :=
    (square.norm.const_mul _).add (memLp_const _)
  exact (h.comp_measurePreserving (measurePreserving_snd (μ := normal))).integrable_sq

theorem dominates (hf : LipschitzWith K f) (v : ℝ) (z : ℝ × ℝ) :
    ‖residual f v z ^ 2‖ ≤ major K z := by
  have hu : ‖marginal normal (quotient f v) z.1‖ ≤ ∫ y, (K:ℝ)*|y| ∂normal :=
    norm_integral_le_of_norm_le (first.abs.const_mul _)
      (Eventually.of_forall fun y => quotient_le hf v (z.1,y))
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((norm_sub_le _ _).trans (add_le_add (quotient_le hf v z) hu)) _

theorem derivative (hf : LipschitzWith K f) :
    Tendsto (fun v => variance f v/v^2) (𝓝[>] 0) (𝓝 (energy (deriv f))) := by
  have ha : ∀ᵐ x ∂normal, DifferentiableAt ℝ f x :=
    (gaussianReal_absolutelyContinuous 0 one_ne_zero).ae_le hf.ae_differentiableAt_real
  have hl : ∀ᵐ z ∂normal.prod normal,
      Tendsto (fun v => residual f v z ^ 2) (𝓝[>] 0) (𝓝 (deriv f z.1 ^ 2*z.2^2)) := by
    filter_upwards [(measurePreserving_fst (ν := normal)).quasiMeasurePreserving.ae ha] with z hz
    rw [← mul_pow]
    exact (residual_limit hf hz z.2).pow 2
  have h := tendsto_integral_filter_of_dominated_convergence (major K)
    (Eventually.of_forall fun v =>
      ((residual_meas hf.continuous.measurable v).pow_const 2).aestronglyMeasurable)
    (Eventually.of_forall fun v => Eventually.of_forall (dominates hf v)) (major_integrable K) hl
  rw [integral_prod_mul (fun x => deriv f x ^ 2) (fun y => y ^ 2),second,mul_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with v hv
  exact (normalize hf (ne_of_gt hv)).symm

end RegularCapacity.Smoothing
end
