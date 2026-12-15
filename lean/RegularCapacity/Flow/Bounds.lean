import RegularCapacity.Flow.Stein
import RegularCapacity.Flow.Chain

/-!
# Uniform spatial derivative bounds away from zero smoothing variance
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Flow

open MeasureTheory Filter Topology Set
open ProbabilityTheory Heat Columns
open Smoothing (normal)
open scoped Real
variable {t s x y g d : ℝ} {f : ℝ → ℝ}

structure Payoff (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  bound : ∀ x, ‖f x‖ ≤ 1

theorem Payoff.growth (h : Payoff f) : Growth f := of_bound h.meas h.bound

theorem Payoff.value (h : Payoff f) (ht : 0 < t) (x : ℝ) :
    ‖conv k f t x‖ ≤ 1 := by
  rw [normal_eq h.meas ht]
  exact bounded_integral fun _ => h.bound _

theorem weighted_norm {p : ℝ → ℝ} (h : Payoff f)
    (hp : ∀ g, |p g| ≤ (g^2+1)/d) (u x : ℝ) :
    ‖∫ g, p g * f (x+u*g) ∂normal‖ ≤ 2/d := by
  have hi : Integrable (fun g : ℝ => g^2) normal := Smoothing.square.integrable_sq
  refine (norm_integral_le_integral_norm _).trans ?_
  apply le_trans (b := ∫ g : ℝ, (g^2+1)/d ∂normal)
  · refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      ((hi.add (integrable_const 1)).div_const _) (Eventually.of_forall fun g => ?_)
    simp only [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (h.bound _)).trans (hp g)
  rw [integral_div,integral_add hi (integrable_const _),Smoothing.second]
  simp; norm_num

theorem Payoff.dx (h : Payoff f) (hd : 0 < d) (ht : d ≤ t) (ho : t ≤ 1) (x : ℝ) :
    ‖conv kx f t x‖ ≤ 2/d := by
  rw [normal_first h.meas (hd.trans_le ht)]
  refine weighted_norm h (d := d) (fun g => ?_) _ _
  have he : t ≤ √t := by
    apply Real.le_sqrt_of_sq_le
    nlinarith
  rw [abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_div₀ (by positivity) (by rw [abs_le]; constructor <;> nlinarith)
    hd (ht.trans he)

theorem Payoff.dxx (h : Payoff f) (hd : 0 < d) (ht : d ≤ t) (x : ℝ) :
    ‖conv kxx f t x‖ ≤ 2/d := by
  rw [normal_second h.meas (hd.trans_le ht)]
  refine weighted_norm h (d := d) (fun g => ?_) _ _
  rw [abs_div,abs_of_pos (hd.trans_le ht)]
  exact div_le_div₀ (by positivity) (by rw [abs_le]; constructor <;> nlinarith) hd ht

end RegularCapacity.Flow
end
