import RegularCapacity.Flow.Balance

/-!
# The derivative of a test expectation in normal coordinates
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Flow

open MeasureTheory Filter Topology Set
open ProbabilityTheory Heat Columns
open Smoothing (normal)
open scoped Real
variable {t s x y g d : ℝ} {f : ℝ → ℝ}

theorem Payoff.mean_velocity (h : Payoff f) (ht : t ∈ Ioo (0:ℝ) 1) (T : Test) :
    (∫ g, T.d (position f t g)*velocity f t g ∂normal) =
      (∫ g, source f T t g ∂normal)/2 := by
  have ht' : t ∈ Ico (0:ℝ) 1 := ⟨ht.1.le,ht.2⟩
  have hp := Real.sqrt_pos.2 ht.1
  obtain ⟨C,hC,hc⟩ := h.test_bound ht' (continuous_d T)
  obtain ⟨h₀,h₁,h₂,hb⟩ := h.fixed ht'
  have hr : Integrable (drift f T t) normal := by
    have hm : Continuous (drift f T t) := ((continuous_d T).comp h₀).mul h₂
    refine integ hm.measurable (C := C*(2/(1-t))) ?_
    intro g
    rw [drift,norm_mul]
    exact mul_le_mul (hc g) (hb g).2 (norm_nonneg _) hC
  have hl : Integrable (fun g => g*tangent f T t g) normal := by
    have hm : Continuous (tangent f T t) := ((continuous_d T).comp h₀).mul h₁
    refine Smoothing.first.mul_bdd hm.aestronglyMeasurable
      (c := C*(2/(1-t))) (Eventually.of_forall fun g => ?_)
    rw [tangent,norm_mul]
    exact mul_le_mul (hc g) (hb g).1 (norm_nonneg _) hC
  calc
    _ = ∫ g, g*tangent f T t g/(2*√t)-drift f T t g/2 ∂normal := by
        apply integral_congr_ae
        refine Eventually.of_forall fun g => ?_
        simp only [tangent,velocity,drift]
        ring
    _ = _ := by
        rw [integral_sub (hl.div_const _) (hr.div_const _),integral_div,integral_div,h.cancel ht']
        field_simp
        ring

theorem Payoff.velocity_bound (h : Payoff f) (hd : 0 < d)
    (ht : d ≤ t) (hs : d ≤ 1-t) (g : ℝ) :
    ‖velocity f t g‖ ≤ (2/d)*‖g‖/(2*√d)+(2/d)/2 := by
  have ht' : 0 < t := hd.trans_le ht
  have h₁ : ‖diffusion f t g‖ ≤ 2/d := h.dx hd hs (sub_le_self _ ht'.le) _
  have h₂ : ‖curvature f t g‖ ≤ 2/d := h.dxx hd hs _
  unfold velocity
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_div,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ 2*√t)]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))
      (by positivity) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht) (by norm_num))
  rw [norm_div,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact div_le_div_of_nonneg_right h₂ (by norm_num)

end RegularCapacity.Flow
end
