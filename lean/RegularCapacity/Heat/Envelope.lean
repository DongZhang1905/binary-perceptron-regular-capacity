import RegularCapacity.Heat.Kernel

/-!
# Uniform local Gaussian bounds for the heat kernel and its derivatives
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Heat

open MeasureTheory Filter Topology Set
open ProbabilityTheory
open scoped Real
variable {t x y d L z u : ℝ} {f : ℝ → ℝ}
variable {C : ℝ}

def coeff (d L : ℝ) := (Real.sqrt (2*Real.pi*d))⁻¹ * Real.exp (L/2)

def bell (L y : ℝ) := Real.exp (-(4*L)⁻¹*y^2)

def factor (d L : ℝ) := 1+(2*(1+L^2))/d^2+d⁻¹

theorem radius (hd : 0 < d) (ht : d ≤ t) (hu : t ≤ L) (hx : |x| ≤ L) (y : ℝ) :
    -(y-x)^2/(2*t) ≤ L/2 + -(4*L)⁻¹*y^2 := by
  have hp := hd.trans_le ht
  have hL := hp.trans_le hu
  have he : -(y-x)^2/(2*t) ≤ -(y-x)^2/(2*L) := by
    rw [neg_div,neg_div]
    exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (by linarith only [hu]))
  apply he.trans
  have hh := (sq_le_sq.mpr (hx.trans (le_abs_self L)) : x^2 ≤ L^2)
  field_simp
  nlinarith only [sq_nonneg (y-2*x),hh]

theorem kernel_bound (hd : 0 < d) (ht : d ≤ t) (hu : t ≤ L) (hx : |x| ≤ L) (y : ℝ) :
    ‖k t x y‖ ≤ coeff d L*bell L y := by
  have hp := hd.trans_le ht
  rw [Real.norm_eq_abs,abs_of_pos (k_pos hp _ _),k,coeff,mul_assoc _ (Real.exp _) _,bell,← Real.exp_add]
  exact mul_le_mul (inv_anti₀ (Real.sqrt_pos.2 (by positivity))
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ht (by positivity))))
    (Real.exp_le_exp.2 (radius hd ht hu hx y)) (Real.exp_pos _).le (by positivity)

theorem polynomial (hd : 0 < d) (ht : d ≤ t) (hx : |x| ≤ L) (y : ℝ) :
    1 + ((y-x)/t)^2 + t⁻¹ ≤ factor d L*(1+y^2) := by
  have hp := hd.trans_le ht
  have hh := (sq_le_sq.mpr (hx.trans (le_abs_self L)) : x^2 ≤ L^2)
  have h₁ : ((y-x)/t)^2 ≤ 2*(1+L^2)*(1+y^2)/d^2 := by
    rw [div_pow]
    apply div_le_div₀ (by positivity) _ (by positivity) (pow_le_pow_left₀ hd.le ht 2)
    nlinarith only [sq_nonneg (y+x),hh,mul_nonneg (sq_nonneg L) (sq_nonneg y)]
  have h₂ : t⁻¹ ≤ d⁻¹ := inv_anti₀ hd ht
  rw [factor,add_mul,add_mul,div_mul_eq_mul_div]
  linarith only [h₁,h₂,sq_nonneg y,mul_nonneg (inv_nonneg.mpr hd.le) (sq_nonneg y)]

end RegularCapacity.Heat
end
