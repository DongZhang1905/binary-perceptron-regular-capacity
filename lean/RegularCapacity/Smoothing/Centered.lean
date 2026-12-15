import RegularCapacity.Smoothing.Quotient

/-!
# Centering the Gaussian difference quotient
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Smoothing

open MeasureTheory Filter Topology Set
open ProbabilityTheory Projection Bridge Polarization
variable {x y s t q v : ℝ} {f g U : ℝ → ℝ}
variable {K : NNReal}

def residual (f : ℝ → ℝ) (v : ℝ) (z : ℝ × ℝ) :=
  quotient f v z-marginal normal (quotient f v) z.1

theorem residual_meas (hf : Measurable f) (v : ℝ) : Measurable (residual f v) :=
  (measurable_quotient hf v).sub ((meas_marginal normal (measurable_quotient hf v)).comp measurable_fst)

theorem mean_limit (hf : LipschitzWith K f) (hd : DifferentiableAt ℝ f x) :
    Tendsto (fun v => marginal normal (quotient f v) x) (𝓝[>] 0) (𝓝 0) := by
  have hh := tendsto_integral_filter_of_dominated_convergence (μ := normal)
    (F := fun v y => quotient f v (x,y)) (f := fun y => deriv f x*y) (l := 𝓝[>] (0:ℝ))
    (fun y => K*|y|) (Eventually.of_forall fun v => (integrable_quotient hf v x).aestronglyMeasurable)
    (Eventually.of_forall fun v => Eventually.of_forall fun y => quotient_le hf v (x,y))
    (first.abs.const_mul _) (Eventually.of_forall (quotient_limit hd))
  rw [integral_const_mul,zero,mul_zero] at hh
  exact hh

theorem residual_limit (hf : LipschitzWith K f) (hd : DifferentiableAt ℝ f x) (y : ℝ) :
    Tendsto (fun v => residual f v (x,y)) (𝓝[>] 0) (𝓝 (deriv f x*y)) := by
  have he := (quotient_limit hd y).sub (mean_limit hf hd)
  rw [sub_zero] at he
  exact he

theorem centered (hf : LipschitzWith K f) (hv : v ≠ 0) (z : ℝ × ℝ) :
    perturbed f v z - marginal normal (perturbed f v) z.1 = v * residual f v z := by
  have he : ∀ y, perturbed f v (z.1,y) = v * quotient f v (z.1,y) + f (center v z.1) := by
    intro y
    unfold perturbed quotient
    rw [mul_div_cancel₀ _ hv,sub_add_cancel]
  obtain ⟨x,y⟩ := z
  unfold residual marginal
  simp only [he,integral_add ((integrable_quotient hf v x).const_mul v) (integrable_const _),
    integral_const_mul,integral_const,probReal_univ,one_smul]
  ring

theorem normalize (hf : LipschitzWith K f) (hv : v ≠ 0) :
    variance f v/v^2 = ∫ z, residual f v z ^ 2 ∂normal.prod normal := by
  unfold variance
  simp_rw [centered hf hv,mul_pow]
  rw [integral_const_mul,mul_div_cancel_left₀ _ (pow_ne_zero _ hv)]

end RegularCapacity.Smoothing
end
