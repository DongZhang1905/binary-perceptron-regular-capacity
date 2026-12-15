import RegularCapacity.Endpoint.Smoothing

/-!
# Drift and volatility after convolution

The density of the state and the densities of the drift and variance
measures are convolved separately. Division by the state density only
takes place after convolution.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Endpoint

open Spectral

open MeasureTheory Filter Topology

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {μ : Measure X} {ν : Measure Y} {K : X → Y → ℝ}
variable {m g k : X → ℝ} {q : ℝ}

structure Flux (μ : Measure X) (q : ℝ) (m g k : X → ℝ) : Prop where
  speed : 0 ≤ q
  state : ∀ x, 0 ≤ m x
  variance : ∀ x, 0 ≤ k x
  mass : (∫ x, m x ∂μ) = 1
  law : Integrable m μ
  noise : Integrable k μ
  measurable : Measurable g
  squared : Integrable (fun x => g x^2*m x) μ
  deficit : Integrable (fun x => loss (q*m x) (k x)) μ

namespace Flux

theorem linear (h : Flux μ q m g k) : Integrable (fun x => g x*m x) μ := by
  apply (h.squared.add h.law).mono'
    (h.measurable.aestronglyMeasurable.mul h.law.1)
  apply Eventually.of_forall
  intro x
  simp only [Pi.mul_apply,Pi.add_apply,Real.norm_eq_abs,abs_mul,abs_of_nonneg (h.state x)]
  rw [← add_one_mul]
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (|g x|-1),sq_abs (g x)])
    (h.state x)

theorem positive (h : Flux μ q m g k) (hK : Smoothing ν K) (y : Y) :
    0 < smooth μ K m y :=
  hK.positive_mass h.law h.state (by rw [h.mass]; norm_num) y

theorem law_preserved [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : Flux μ q m g k) (hK : Smoothing ν K) :
    (∫ y, smooth μ K m y ∂ν) = 1 := (hK.preserves h.law).trans h.mass

theorem drift_point (h : Flux μ q m g k) (hK : Smoothing ν K) (y : Y) :
    (smooth μ K (fun x => g x*m x) y)^2/smooth μ K m y ≤
      smooth μ K (fun x => g x^2*m x) y :=
  weighted_drift (w := fun x => K x y) (fun x => (hK.positive x y).le) h.state
    (hK.at_point h.law y) (hK.at_point h.linear y) (hK.at_point h.squared y)

theorem variance_point (h : Flux μ q m g k) (hK : Smoothing ν K) (y : Y) :
    loss (q*smooth μ K m y) (smooth μ K k y) ≤
      smooth μ K (fun x => loss (q*m x) (k x)) y := by
  rw [← Smoothing.scale]
  exact weighted_loss (w := fun x => K x y) (fun x => (hK.positive x y).le)
    (fun x => mul_nonneg h.speed (h.state x)) h.variance
    (hK.at_point (h.law.const_mul q) y) (hK.at_point h.noise y)
    (hK.at_point h.deficit y)

end Flux

end RegularCapacity.Endpoint
end
