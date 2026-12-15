import RegularCapacity.Stationary.Check
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Bernstein bounds on a whole cell

The integer operations are interpreted as exact operations on homogeneous
polynomials. Hence a single list of coefficient signs works at every
real point of a cell, including the two endpoints.
-/
set_option autoImplicit false

noncomputable section
namespace RegularCapacity.Stationary

def P3.eval (p : P3) (x t : ℝ) : ℝ :=
  (p.a0 : ℝ) * x^3 +
  (p.a1 : ℝ) * x^2 * t +
  (p.a2 : ℝ) * x * t^2 +
  (p.a3 : ℝ) * t^3

def P4.eval (p : P4) (x t : ℝ) : ℝ :=
  (p.a0 : ℝ) * x^4 +
  (p.a1 : ℝ) * x^3 * t +
  (p.a2 : ℝ) * x^2 * t^2 +
  (p.a3 : ℝ) * x * t^3 +
  (p.a4 : ℝ) * t^4

def P5.eval (p : P5) (x t : ℝ) : ℝ :=
  (p.a0 : ℝ) * x^5 +
  (p.a1 : ℝ) * x^4 * t +
  (p.a2 : ℝ) * x^3 * t^2 +
  (p.a3 : ℝ) * x^2 * t^3 +
  (p.a4 : ℝ) * x * t^4 +
  (p.a5 : ℝ) * t^5

theorem P3.eval_times (p : P3) (a b : ℤ) (x t : ℝ) :
    (p.times a b).eval x t = (a*x + b*t) * p.eval x t := by
  simp only [times, P4.eval, eval, Int.cast_add, Int.cast_mul]
  ring

theorem P4.eval_times (p : P4) (a b : ℤ) (x t : ℝ) :
    (p.times a b).eval x t = (a*x + b*t) * p.eval x t := by
  simp only [times, P5.eval, eval, Int.cast_add, Int.cast_mul]
  ring

theorem P5.eval_scale (p : P5) (a : ℤ) (x t : ℝ) :
    (p.scale a).eval x t = a * p.eval x t := by
  simp only [scale, eval, Int.cast_mul]
  ring

theorem P5.eval_sub (p q : P5) (x t : ℝ) :
    (p.sub q).eval x t = p.eval x t - q.eval x t := by
  simp only [sub, eval, Int.cast_sub]
  ring

theorem cube_eval (x t : ℝ) : cube.eval x t = (x+t)^3 := by
  norm_num [cube, P3.eval]
  ring

theorem P5.eval_nonneg (p : P5) (hp : p.good = true) {x t : ℝ}
    (hx : 0 ≤ x) (ht : 0 ≤ t) : 0 ≤ p.eval x t := by
  simp only [good, Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩ := hp
  unfold eval
  positivity

theorem heightDen_pos : (0:ℝ) < heightDen := by norm_num [heightDen]
theorem volDen_pos : (0:ℝ) < volDen := by norm_num [volDen]

namespace Cell

theorem good_iff (c : Cell) : c.good = true ↔
    c.obstacle.good = true ∧ c.drift.good = true ∧ c.generator.good = true ∧
    0 ≤ c.l ∧ c.l ≤ volDen ∧ 0 ≤ c.r ∧ c.r ≤ volDen ∧
    0 < c.v.a0 ∧ 0 < c.v.a1 ∧ 0 < c.v.a2 ∧
    0 < c.v.a3 ∧ 0 < c.v.a4 ∧ 0 < c.v.a5 := by
  simp only [good, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

def localTime (c : Cell) (y : ℝ) : ℝ := 40*y - c.k
def left (c : Cell) : ℝ := c.k / 40
def right (c : Cell) : ℝ := ((c.k : ℝ) + 1) / 40
def H (c : Cell) (y : ℝ) : ℝ :=
  c.height.eval (1 - c.localTime y) (c.localTime y) / heightDen
def σ (c : Cell) (y : ℝ) : ℝ :=
  (c.l*(1 - c.localTime y) + c.r*c.localTime y) / volDen

theorem local_bounds (c : Cell) {y : ℝ} (hy : y ∈ Set.Icc c.left c.right) :
    0 ≤ 1 - c.localTime y ∧ 0 ≤ c.localTime y := by
  obtain ⟨a,b⟩ := hy
  unfold left at a
  unfold right at b
  unfold localTime
  constructor <;> linarith

theorem σ_bounds {c : Cell} (hc : c.good = true)
    {y : ℝ} (hy : y ∈ Set.Icc c.left c.right) :
    0 ≤ c.σ y ∧ c.σ y ≤ 1 := by
  obtain ⟨_,_,_,hl,hl',hr,hr',_⟩ := c.good_iff.mp hc
  obtain ⟨hx,ht⟩ := c.local_bounds hy
  have h₁ := mul_le_mul_of_nonneg_right (Int.cast_le (R := ℝ) |>.2 hl') hx
  have h₂ := mul_le_mul_of_nonneg_right (Int.cast_le (R := ℝ) |>.2 hr') ht
  have hd := volDen_pos
  unfold σ
  constructor
  · positivity
  · rw [div_le_iff₀ hd]
    linarith

theorem H_pos {c : Cell} (hc : c.good = true)
    {y : ℝ} (hy : y ∈ Set.Icc c.left c.right) : 0 < c.H y := by
  obtain ⟨_,_,_,_,_,_,_,h₀,h₁,h₂,h₃,h₄,h₅⟩ := c.good_iff.mp hc
  obtain ⟨hx,ht⟩ := c.local_bounds hy
  apply div_pos _ heightDen_pos
  simp only [height, P5.eval, Int.cast_mul, Int.cast_ofNat]
  rcases eq_or_lt_of_le ht with h|h
  · rw [← h]
    simp
    positivity
  · positivity

theorem obstacle_identity (c : Cell) (y : ℝ) :
    c.obstacle.eval (1 - c.localTime y) (c.localTime y) =
      heightDen * (volDen:ℝ)^2 * (c.H y - (1 - c.σ y)^2) := by
  simp only [obstacle, P5.eval_sub, P5.eval_scale, P4.eval_times, P3.eval_times,
    cube_eval, sub_add_cancel, one_pow, H, σ, Int.cast_mul, Int.cast_sub]
  have hd := heightDen_pos.ne'
  have hv := volDen_pos.ne'
  field_simp
  ring

theorem obstacle_bound {c : Cell} (hc : c.good = true)
    {y : ℝ} (hy : y ∈ Set.Icc c.left c.right) :
    (1 - c.σ y)^2 ≤ c.H y := by
  obtain ⟨hx,ht⟩ := c.local_bounds hy
  have hp := c.obstacle.eval_nonneg (c.good_iff.mp hc).1 hx ht
  rw [obstacle_identity] at hp
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hp
    (mul_pos heightDen_pos (pow_pos volDen_pos 2)))

end Cell
end RegularCapacity.Stationary
