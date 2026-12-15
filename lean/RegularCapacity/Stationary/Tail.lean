import RegularCapacity.Stationary.Joins

/-!
# The unbounded cell

The Gaussian tail is joined to the last quintic with equal value and equal
first derivative. The differential inequality holds through the entire tail.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Stationary

def boundary : ℝ := lastCell.right
def factor : ℝ := lastCell.H boundary / boundary^2
def kernel (y : ℝ) := Real.exp ((boundary^2 - y^2)/2)
def tail (y : ℝ) := factor * y^2 * kernel y
def slope (y : ℝ) := factor * (2*y - y^3) * kernel y
def curvature (y : ℝ) := factor * (2 - 5*y^2 + y^4) * kernel y

theorem boundary_eq : boundary = 181/40 := last_knot
theorem boundary_gt : 2 < boundary := by rw [boundary_eq]; norm_num
theorem boundary_pos : 0 < boundary := lt_trans (by norm_num) boundary_gt
theorem factor_pos : 0 < factor :=
  div_pos last_pos (pow_pos boundary_pos 2)

theorem kernel_pos (y : ℝ) : 0 < kernel y := Real.exp_pos _

theorem kernel_deriv (y : ℝ) :
    HasDerivAt kernel (-y * kernel y) y := by
  have h := ((Cell.power_derivative (hasDerivAt_id' y) 2).const_sub (boundary^2)).div_const 2
  convert h.exp using 1 <;> try rfl
  norm_num [kernel]
  ring

theorem tail_deriv (y : ℝ) : HasDerivAt tail (slope y) y := by
  convert ((Cell.power_derivative (hasDerivAt_id' y) 2).const_mul factor).mul (kernel_deriv y) using 1 <;> try rfl
  norm_num [slope]
  ring

theorem slope_deriv (y : ℝ) : HasDerivAt slope (curvature y) y := by
  have h := ((hasDerivAt_id' y).const_mul 2).sub (Cell.power_derivative (hasDerivAt_id' y) 3)
  convert (h.const_mul factor).mul (kernel_deriv y) using 1 <;> try rfl
  norm_num [curvature]
  ring

theorem deriv_tail : deriv tail = slope := funext fun y => (tail_deriv y).deriv
theorem deriv_slope : deriv slope = curvature := funext fun y => (slope_deriv y).deriv

theorem tail_joins :
    tail boundary = lastCell.H boundary ∧
    deriv tail boundary = deriv lastCell.H boundary ∧ lastCell.σ boundary = 1 := by
  have h : kernel boundary = 1 := by simp [kernel]
  have hb := boundary_pos.ne'
  have hd : deriv lastCell.H boundary =
      lastCell.H boundary * (2 / boundary - boundary) := last_slope
  refine ⟨?_,?_,last_volatility⟩
  · rw [tail, h, factor, mul_one]
    field_simp
  · rw [deriv_tail, hd, slope, h, factor]
    field_simp

theorem tail_generator (y : ℝ) :
    tail y + y * deriv tail y / 2 + deriv (deriv tail) y / 2 =
      factor * (1 - y^2 / 2) * kernel y := by
  rw [deriv_tail, deriv_slope]
  unfold tail slope curvature
  ring

theorem tail_bounds {y : ℝ} (hy : boundary ≤ y) :
    0 < tail y ∧ deriv tail y < 0 ∧
    tail y + y * deriv tail y / 2 + deriv (deriv tail) y / 2 ≤ 0 := by
  have h₂ := lt_of_lt_of_le boundary_gt hy
  have hp : 0 < y := lt_of_lt_of_le boundary_pos hy
  have hn : 2 - y^2 < 0 := by nlinarith
  have h' : 2*y - y^3 < 0 := by nlinarith only [mul_neg_of_pos_of_neg hp hn]
  refine ⟨mul_pos (mul_pos factor_pos (pow_pos hp 2)) (kernel_pos y),?_,?_⟩
  · rw [deriv_tail, slope]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg factor_pos h') (kernel_pos y)
  · rw [tail_generator]
    exact (mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg factor_pos (by linarith only [hn])) (kernel_pos y)).le

end RegularCapacity.Stationary
