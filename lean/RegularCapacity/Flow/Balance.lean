import RegularCapacity.Flow.Fixed

/-!
# Cancellation of the heat drift by Gaussian integration by parts
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Flow

open MeasureTheory Filter Topology Set
open ProbabilityTheory Heat Columns
open Smoothing (normal)
open scoped Real
variable {t s x y g d : ℝ} {f : ℝ → ℝ}

def tangent (f : ℝ → ℝ) (T : Test) (t g : ℝ) := T.d (position f t g)*diffusion f t g
def source (f : ℝ → ℝ) (T : Test) (t g : ℝ) := T.dd (position f t g)*diffusion f t g^2
def drift (f : ℝ → ℝ) (T : Test) (t g : ℝ) := T.d (position f t g)*curvature f t g

theorem Payoff.cancel (h : Payoff f) (ht : t ∈ Ico (0:ℝ) 1) (T : Test) :
    (∫ g, g*tangent f T t g ∂normal) = √t *
      ((∫ g, source f T t g ∂normal) + ∫ g, drift f T t g ∂normal) := by
  obtain ⟨C,hC,hc⟩ := h.test_bound ht (continuous_d T)
  obtain ⟨D,hD,hd⟩ := h.test_bound ht T.continuous
  obtain ⟨hp,hx,hxx,hb⟩ := h.fixed ht
  let K := 2/(1-t)
  have hm : Continuous (source f T t) := (T.continuous.comp hp).mul (hx.pow 2)
  have hr : Continuous (drift f T t) := ((continuous_d T).comp hp).mul hxx
  have hd' (g) : ‖drift f T t g‖ ≤ C*K := by
    rw [drift,norm_mul]
    exact mul_le_mul (hc g) (hb g).2 (norm_nonneg _) hC
  have hi : Integrable (source f T t) normal := h.weighted ht T.continuous
  rw [← integral_add hi (integ hr.measurable hd'),← integral_const_mul]
  apply stein (q := fun g => √t*(source f T t g + drift f T t g)) (C := C*K) (K := √t*(D*K^2+C*K)) _
    (continuous_const.mul (hm.add hr))
  · intro g
    rw [tangent,norm_mul]
    exact mul_le_mul (hc g) (hb g).1 (norm_nonneg _) hC
  · intro g
    rw [norm_mul,Real.norm_of_nonneg (Real.sqrt_nonneg t)]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ (hd' g)))
      (Real.sqrt_nonneg _)
    rw [source,norm_mul,norm_pow]
    exact mul_le_mul (hd g) (pow_le_pow_left₀ (norm_nonneg _) (hb g).1 2) (sq_nonneg _) hD
  · intro g
    have h' := ((T.second _).comp g (h.space ht.2 g)).mul (h.space₂ ht.2 g)
    convert h' using 1 <;> try rfl
    simp only [source,drift,Function.comp_apply]
    ring

end RegularCapacity.Flow
end
