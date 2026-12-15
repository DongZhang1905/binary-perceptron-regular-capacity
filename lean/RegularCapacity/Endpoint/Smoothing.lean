import RegularCapacity.Endpoint.WeightedCost

/-!
# Positive smoothing of mass, drift and variance

This covers smoothing after wrapping the real line onto a circle.
The kernel must be bounded and have unit integral in its output
variable. Its spatial derivatives are not used for the cost bound.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Endpoint

open Spectral

open MeasureTheory Filter Topology

structure Smoothing {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure Y) (K : X → Y → ℝ) : Prop where
  measurable : Measurable (Function.uncurry K)
  positive : ∀ x y, 0 < K x y
  bounded : ∃ C : ℝ, ∀ x y, K x y ≤ C
  normalized : ∀ x, ∫ y, K x y ∂ν = 1

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {μ : Measure X} {ν : Measure Y} {K : X → Y → ℝ} {f : X → ℝ}

def smooth (μ : Measure X) (K : X → Y → ℝ) (f : X → ℝ) (y : Y) :=
  ∫ x, K x y*f x ∂μ

namespace Smoothing

theorem at_point (h : Smoothing ν K) (hf : Integrable f μ) (y : Y) :
    Integrable (fun x => K x y*f x) μ := by
  obtain ⟨C,hC⟩ := h.bounded
  have hm : Measurable (fun x => K x y) :=
    h.measurable.comp (measurable_id.prodMk measurable_const)
  apply (hf.norm.const_mul C).mono' (hm.aestronglyMeasurable.mul hf.1)
  apply Eventually.of_forall
  intro x
  rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs,abs_of_pos (h.positive x y)]
  exact mul_le_mul_of_nonneg_right (hC _ _) (norm_nonneg _)

theorem positive_mass (h : Smoothing ν K) (hf : Integrable f μ)
    (h₀ : ∀ x, 0 ≤ f x) (hm : 0 < ∫ x, f x ∂μ) (y : Y) : 0 < smooth μ K f y := by
  have he : Function.support (fun x => K x y*f x) = Function.support f := by
    ext x
    simp only [Function.mem_support,mul_ne_zero_iff]
    exact and_iff_right (h.positive x y).ne'
  rw [smooth,integral_pos_iff_support_of_nonneg (fun x =>
    mul_nonneg (h.positive x y).le (h₀ x)) (h.at_point hf y),he]
  exact (integral_pos_iff_support_of_nonneg h₀ hf).mp hm

omit [MeasurableSpace Y] in
theorem scale (μ : Measure X) (K : X → Y → ℝ) (f : X → ℝ) (q : ℝ) (y : Y) :
    smooth μ K (fun x => q*f x) y = q*smooth μ K f y := by
  rw [smooth,smooth,← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => by dsimp only; ring)

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

omit [IsFiniteMeasure μ] in
theorem product (h : Smoothing ν K) (hf : Integrable f μ) :
    Integrable (Function.uncurry (fun x y => K x y*f x)) (μ.prod ν) := by
  obtain ⟨C,hC⟩ := h.bounded
  have hi := hf.comp_fst ν
  apply (hi.norm.const_mul C).mono' (h.measurable.aestronglyMeasurable.mul hi.1)
  apply Eventually.of_forall
  rintro ⟨x,y⟩
  rw [Pi.mul_apply,Function.uncurry_apply_pair,norm_mul,Real.norm_eq_abs,
    abs_of_pos (h.positive x y)]
  exact mul_le_mul_of_nonneg_right (hC _ _) (norm_nonneg _)

theorem integrable (h : Smoothing ν K) (hf : Integrable f μ) :
    Integrable (smooth μ K f) ν :=
  (h.product hf).integral_prod_right

theorem preserves (h : Smoothing ν K) (hf : Integrable f μ) :
    (∫ y, smooth μ K f y ∂ν) = ∫ x, f x ∂μ := by
  unfold smooth
  rw [← integral_integral_swap (h.product hf)]
  simp only [integral_mul_const,h.normalized,one_mul]

end Smoothing

end RegularCapacity.Endpoint
end
