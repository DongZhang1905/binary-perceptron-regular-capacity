import RegularCapacity.Spectral.Elimination

/-!
# The two square duals in the endpoint argument

The volatility test is evaluated on both the regular and singular
parts of the row measures. Scaling the optimal fraction by a number
below one keeps the test bounded even at a vanishing variance.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Endpoint

open Spectral

variable {r s P b d θ : ℝ}

def weight (d : ℝ) : ℝ := d/(1+d)

theorem weight_bounds (hd : 0 ≤ d) : weight d ∈ Set.Ico (0:ℝ) 1 :=
  ⟨div_nonneg hd (by positivity), (div_lt_one (by positivity)).mpr (by linarith)⟩

theorem weight_penalty (ht : θ < 1) : weight (penalty θ) = θ := by
  have hp : 0 < 1-θ := by linarith
  have he : 1+penalty θ = 1/(1-θ) := by
    unfold penalty
    field_simp
    ring
  rw [weight,he,penalty]
  field_simp

theorem drift_dual (hP : 0 ≤ P) (hb : P = 0 → b = 0) (l : ℝ) :
    2*l*b-P*l^2 ≤ b^2/P := by
  rcases hP.eq_or_lt with h0|hp
  · simp [hb h0.symm,← h0]
  rw [le_div_iff₀ hp]
  nlinarith [sq_nonneg (b-P*l)]

theorem variance_dual (hr : 0 ≤ r) (hs : 0 ≤ s) (hd : 0 ≤ d) :
    weight d*r-d*s ≤ loss r s := by
  have hp : 0 < 1+d := by positivity
  unfold loss weight
  rw [div_mul_eq_mul_div,sub_le_iff_le_add,div_le_iff₀ hp]
  rcases le_total (√r) (√s) with h|h
  · rw [max_eq_left (sub_nonpos.mpr h)]
    have he : r ≤ s := by
      simpa only [Real.sq_sqrt hr,Real.sq_sqrt hs] using
        pow_le_pow_left₀ (Real.sqrt_nonneg r) h 2
    nlinarith [mul_le_mul_of_nonneg_left he hd,mul_nonneg (sq_nonneg d) hs]
  · rw [max_eq_right (sub_nonneg.mpr h)]
    have hz := sq_nonneg (√r-(1+d)*√s)
    rw [sub_sq,mul_pow,Real.sq_sqrt hr,Real.sq_sqrt hs] at hz
    rw [sub_sq,Real.sq_sqrt hr,Real.sq_sqrt hs]
    linarith

def rowTest (θ r s : ℝ) := penalty (θ*deficit r s)

theorem rowTest_bounds (hr : 0 ≤ r) (ht : θ ∈ Set.Ico (0 : ℝ) 1) :
    rowTest θ r s ∈ Set.Icc (0 : ℝ) (penalty θ) := by
  have h := (deficit_bounds (R := s) hr).1
  have h₀ := mul_nonneg ht.1 h.1
  have h₁ := mul_le_of_le_one_right ht.1 h.2
  have hp := sub_pos.mpr (h₁.trans_lt ht.2)
  unfold rowTest penalty
  exact ⟨div_nonneg h₀ hp.le,div_le_div₀ ht.1 h₁ (sub_pos.mpr ht.2)
    (sub_le_sub_left h₁ 1)⟩

theorem rowTest_gain (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : θ ∈ Set.Ico (0 : ℝ) 1) :
    θ*loss r s ≤ weight (rowTest θ r s)*r-rowTest θ r s*s := by
  have hu := (deficit_bounds (R := s) hr).1
  have h := (mul_le_of_le_one_right ht.1 hu.2).trans_lt ht.2
  rw [rowTest,weight_penalty h,(deficit_bounds hr).2,← mul_assoc]
  exact gain hr hs ht.1 ht.2

end RegularCapacity.Endpoint
end
