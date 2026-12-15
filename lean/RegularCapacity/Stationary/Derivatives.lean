import RegularCapacity.Stationary.Bernstein
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Differentiation of the stationary majorant on each closed cell

Derivatives are of the polynomial extension, including at the endpoints.
Only the first derivative is claimed to agree across a knot.
-/

set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Stationary.Cell

def H₁ (c : Cell) (y : ℝ) : ℝ :=
  200 * c.first.eval (1 - c.localTime y) (c.localTime y) / heightDen

def H₂ (c : Cell) (y : ℝ) : ℝ :=
  32000 * c.second.eval (1 - c.localTime y) (c.localTime y) / heightDen

theorem power_derivative {f : ℝ → ℝ} {df x : ℝ} (h : HasDerivAt f df x) (n : ℕ) :
    HasDerivAt (fun y => f y ^ n) ((n:ℝ) * (f x)^(n-1) * df) x := by
  induction n with
  | zero =>
    simpa using! (hasDerivAt_const x (1:ℝ))
  | succ n ih =>
    simp only [Nat.succ_sub_one, pow_succ, Nat.cast_succ]
    convert ih.mul h using 1
    cases n with
    | zero => simp
    | succ n =>
      simp only [Nat.succ_sub_one, pow_succ, Nat.cast_succ]
      ring

theorem hasDeriv_localTime (c : Cell) (y : ℝ) : HasDerivAt c.localTime 40 y := by
  unfold localTime
  simpa only [id, mul_one] using!
    ((hasDerivAt_id' y).const_mul (40:ℝ)).sub_const (c.k:ℝ)

theorem hasDeriv_H (c : Cell) (y : ℝ) : HasDerivAt c.H (c.H₁ y) y := by
  have ht := c.hasDeriv_localTime y
  have hx := ht.const_sub 1
  have d₀ := (power_derivative hx 5).const_mul (c.height.a0:ℝ)
  have d₁ := ((power_derivative hx 4).const_mul (c.height.a1:ℝ)).mul ht
  have d₂ := ((power_derivative hx 3).const_mul (c.height.a2:ℝ)).mul (power_derivative ht 2)
  have d₃ := ((power_derivative hx 2).const_mul (c.height.a3:ℝ)).mul (power_derivative ht 3)
  have d₄ := (hx.const_mul (c.height.a4:ℝ)).mul (power_derivative ht 4)
  have d₅ := (power_derivative ht 5).const_mul (c.height.a5:ℝ)
  convert (((((d₀.add d₁).add d₂).add d₃).add d₄).add d₅).div_const (heightDen:ℝ)
    using 1 <;> try rfl
  norm_num [H₁, P4.eval, height, first, Int.cast_mul, Int.cast_sub, Int.cast_ofNat]
  ring

theorem hasDeriv_H₁ (c : Cell) (y : ℝ) : HasDerivAt c.H₁ (c.H₂ y) y := by
  have ht := c.hasDeriv_localTime y
  have hx := ht.const_sub 1
  have d₀ := (power_derivative hx 4).const_mul (c.first.a0:ℝ)
  have d₁ := ((power_derivative hx 3).const_mul (c.first.a1:ℝ)).mul ht
  have d₂ := ((power_derivative hx 2).const_mul (c.first.a2:ℝ)).mul (power_derivative ht 2)
  have d₃ := (hx.const_mul (c.first.a3:ℝ)).mul (power_derivative ht 3)
  have d₄ := (power_derivative ht 4).const_mul (c.first.a4:ℝ)
  convert (((((d₀.add d₁).add d₂).add d₃).add d₄).const_mul 200).div_const (heightDen:ℝ)
    using 1 <;> try rfl
  norm_num [H₂, P3.eval, first, second, Int.cast_mul, Int.cast_add,
    Int.cast_sub, Int.cast_ofNat]
  ring

theorem deriv_H (c : Cell) : deriv c.H = c.H₁ :=
  funext fun y => (c.hasDeriv_H y).deriv

theorem deriv_H₁ (c : Cell) : deriv c.H₁ = c.H₂ :=
  funext fun y => (c.hasDeriv_H₁ y).deriv

theorem drift_identity (c : Cell) (y : ℝ) :
    c.drift.eval (1 - c.localTime y) (c.localTime y) =
      (heightDen:ℝ) * (-2*c.H y - y*c.H₁ y) := by
  have hi : (c.k:ℝ)*(1 - c.localTime y) + ((c.k:ℝ) + 1)*c.localTime y = 40*y := by
    unfold localTime
    ring
  simp only [drift, P5.eval_sub, P5.eval_scale, P4.eval_times,
    Int.cast_add, Int.cast_one, Int.cast_neg, Int.cast_ofNat, hi, H, H₁]
  have hd := heightDen_pos.ne'
  field_simp
  ring

theorem generator_identity (c : Cell) (y : ℝ) :
    c.generator.eval (1 - c.localTime y) (c.localTime y) =
      heightDen * (volDen:ℝ)^2 * (-2*c.H y - y*c.H₁ y - (c.σ y)^2*c.H₂ y) := by
  simp only [generator, P5.eval_sub, P5.eval_scale, P4.eval_times, P3.eval_times,
    drift_identity, Int.cast_mul, Int.cast_ofNat, σ, H₂]
  have hd := heightDen_pos.ne'
  have hv := volDen_pos.ne'
  field_simp

theorem drift_bound {c : Cell} (hc : c.good = true)
    {y : ℝ} (hy : y ∈ Set.Icc c.left c.right) :
    c.H y + y*c.H₁ y / 2 ≤ 0 := by
  obtain ⟨hx,ht⟩ := c.local_bounds hy
  have hp := c.drift.eval_nonneg (c.good_iff.mp hc).2.1 hx ht
  rw [drift_identity] at hp
  linarith only [nonneg_of_mul_nonneg_right hp heightDen_pos]

theorem generator_bound {c : Cell} (hc : c.good = true)
    {y : ℝ} (hy : y ∈ Set.Icc c.left c.right) :
    c.H y + y*c.H₁ y / 2 + c.σ y ^ 2*c.H₂ y / 2 ≤ 0 := by
  obtain ⟨hx,ht⟩ := c.local_bounds hy
  have hp := c.generator.eval_nonneg (c.good_iff.mp hc).2.2.1 hx ht
  rw [generator_identity] at hp
  linarith only [nonneg_of_mul_nonneg_right hp (mul_pos heightDen_pos (pow_pos volDen_pos 2))]

/-- Both differential inequalities and the obstacle on every bounded cell
of Appendix C. The domain ranges over every real point in the cell. -/
theorem stationary (c : Cell) (hc : c ∈ cells)
    (y : ℝ) (hy : y ∈ Set.Icc c.left c.right) :
    0 < c.H y ∧ c.σ y ∈ Set.Icc (0:ℝ) 1 ∧
    (1 - c.σ y)^2 ≤ c.H y ∧
    c.H y + y * deriv c.H y / 2 ≤ 0 ∧
    c.H y + y * deriv c.H y / 2 + c.σ y ^ 2 * deriv (deriv c.H) y / 2 ≤ 0 := by
  have h := cell_good c hc
  rw [deriv_H, deriv_H₁]
  exact ⟨H_pos h hy, σ_bounds h hy, obstacle_bound h hy,
    drift_bound h hy, generator_bound h hy⟩

end RegularCapacity.Stationary.Cell
