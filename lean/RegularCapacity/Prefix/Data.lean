import RegularCapacity.Poincare.Conditional

/-!
# Initialization with a possibly slack total test
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Prefix

open MeasureTheory Filter Topology Set
open Smoothing Start Split
open scoped Real
variable {a b Q s t v : ℝ} {f U : ℝ → ℝ}

/-- Use the locally absolutely continuous representative for the one-dimensional
Sobolev function. No equality in either test is needed. -/
structure Data (a Q : ℝ) (f U : ℝ → ℝ) : Prop where
  range : Q ∈ Ioo (0:ℝ) 1
  mono : Monotone f
  odd : Function.Odd f
  bound : ∀ x, f x ∈ Icc (-1:ℝ) 1
  absolute : ∀ x y, AbsolutelyContinuousOnInterval f x y
  derivative : MemLp (deriv f) 2 normal
  variance : energy f = Q
  margin : ∀ x, 0 ≤ U x
  monotone : Monotone U
  lipschitz : LipschitzWith 1 U
  total : a * energy (displacement Q U) ≤ covariance f ^ 2
  slope : energy (deriv f) * energy (deriv (displacement Q U)) ≤ Q * energy (displacement Q U)

theorem of_tests (h : Tests a Q f U) : Data a Q f U :=
  ⟨h.range,h.mono,h.odd,h.bound,h.absolute,h.derivative,h.variance,h.margin,h.monotone,
    h.lipschitz,h.tight.le,h.slope⟩

theorem reflect : MeasurePreserving (fun x : ℝ => -x) normal normal :=
  ⟨measurable_id.neg,by rw [normal,ProbabilityTheory.gaussianReal_map_neg,neg_zero]⟩

variable (h : Data a Q f U)

include h in
theorem Data.mem : MemLp f 2 normal :=
  MemLp.of_bound (Poincare.continuous h.absolute).measurable.aestronglyMeasurable 1
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact abs_le.mpr (h.bound x))

include h in
theorem Data.centered : (∫ x, f x ∂normal) = 0 := by
  have he := Polarization.pull reflect h.mem.aestronglyMeasurable
  simp only [h.odd _,integral_neg] at he
  linarith only [he]

include h in
theorem Data.shift_mem : MemLp (displacement Q U) 2 normal :=
  (lip_mem (displacement_lipschitz h.monotone h.lipschitz Q)).1

include h in
theorem Data.floor : Q/2 ≤ energy (displacement Q U) := by
  let d := displacement Q U
  have hi : MemLp d 2 normal := h.shift_mem
  have hb : (∫ x, Q*x^2 ∂normal) ≤ ∫ x, d x^2 + d (-x)^2 ∂normal := by
    refine integral_mono (Smoothing.square.integrable_sq.const_mul _)
      (hi.integrable_sq.add (hi.comp_measurePreserving reflect).integrable_sq) (fun x => ?_)
    change Q * x^2 ≤ d x^2 + d (-x)^2
    rw [← Real.sq_sqrt h.range.1.le,← mul_pow]
    rcases le_total (√Q*x) 0 with hx|hx
    · have hh : -(√Q*x) ≤ d x := by
        unfold d displacement shift
        linarith only [h.margin (√Q*x)]
      exact (neg_sq (√Q*x)) ▸ (pow_le_pow_left₀ (neg_nonneg.mpr hx) hh 2).trans
        (le_add_of_nonneg_right (sq_nonneg _))
    have hh : √Q*x ≤ d (-x) := by
      unfold d displacement shift
      rw [mul_neg]
      linarith only [h.margin (-(√Q*x))]
    exact (pow_le_pow_left₀ hx hh 2).trans (le_add_of_nonneg_left (sq_nonneg _))
  have hneg : Integrable (fun x => d (-x)^2) normal := (hi.comp_measurePreserving reflect).integrable_sq
  rw [integral_const_mul,second,mul_one,integral_add hi.integrable_sq hneg,
    Polarization.pull reflect hi.integrable_sq.aestronglyMeasurable] at hb
  change Q/2 ≤ ∫ x, d x^2 ∂normal
  linarith only [hb]

include h in
theorem Data.positive (ha : 0 < a) : 0 < covariance f ^ 2 :=
  (mul_pos ha (lt_of_lt_of_le (half_pos h.range.1) h.floor)).trans_le h.total

end RegularCapacity.Prefix
end
