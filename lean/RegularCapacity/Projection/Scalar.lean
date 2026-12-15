import RegularCapacity.Projection.Budget

/-!
# The projection cost for a time-changed scalar control

The row coefficients are √P times the drift control and √Q times
the volatility control. Projecting only charges a shortfall. The
resulting cost fits the full squared volatility budget, including at
zero clock speeds.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Projection

open MeasureTheory Filter Topology

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
variable {μ : Measure ℝ} {C : Clock μ}

theorem scaled_shortfall {q : ℝ} (hq : 0 ≤ q) (x : ℝ) :
    (max 0 (√q-√q*x))^2 ≤ q*(x-1)^2 := by
  rcases le_total (√q) (√q*x) with h|h
  · rw [max_eq_left (sub_nonpos.mpr h),zero_pow (by norm_num)]
    exact mul_nonneg hq (sq_nonneg _)
  · rw [max_eq_right (sub_nonneg.mpr h),
      show √q-√q*x = -(√q*(x-1)) by ring,neg_sq,mul_pow,Real.sq_sqrt hq]

omit [IsFiniteMeasure ν] in
theorem scaled_drift {P : ℝ} (hP : 0 ≤ P) (b : Lp ℝ 2 ν) :
    ‖(√P) • b‖^2/P ≤ ‖b‖^2 := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,
    Real.sq_sqrt hP]
  rcases hP.eq_or_lt with h|h
  · rw [← h,div_zero]; positivity
  exact le_of_eq (mul_div_cancel_left₀ _ h.ne')

def accelerated (P : ℝ → ℝ) (b : ℝ → Lp ℝ 2 ν) (x : ℝ) := (√(P x)) • b x

theorem scaled_volatility (C : Clock μ) (v : ℝ → Lp ℝ 2 ν) (x : ℝ) :
    ‖shortfall C (unit ν) (response C (accelerated C.Q v)) x‖^2 ≤
      C.Q x * ‖v x-unit ν‖^2 := by
  have hs := Lp.memLp (shortfall C (unit ν) (response C (accelerated C.Q v)) x)
  rw [norm_sq,norm_sq,← integral_const_mul]
  apply integral_mono_ae hs.integrable_sq ((Lp.memLp (v x-unit ν)).integrable_sq.const_mul _)
  filter_upwards [shortfall_ae C (accelerated C.Q v) x,
    Lp.coeFn_smul (√(C.Q x)) (v x),Lp.coeFn_sub (v x) (unit ν),
    Lp.coeFn_const 2 ν (1:ℝ)] with ω hf hv hd hu
  rw [hf,accelerated,hv,Pi.smul_apply,smul_eq_mul,hd,Pi.sub_apply,unit,hu,Function.const_apply]
  exact scaled_shortfall (C.reference _) _

theorem scalar_cost (C : Clock μ) (b v : ℝ → Lp ℝ 2 ν) (x : ℝ) :
    cost C (accelerated C.P b) (accelerated C.Q v) x ≤
      ‖b x‖^2+C.Q x/C.p x*‖v x-unit ν‖^2 := by
  change (∫ ω, (accelerated C.P b x ω)^2 ∂ν)/C.P x +
    (∫ ω, (max 0 (√(C.Q x)-accelerated C.Q v x ω))^2 ∂ν)/C.p x ≤ _
  rw [← price_eq,price,div_mul_eq_mul_div]
  exact add_le_add (scaled_drift (C.physical x) _)
    (div_le_div_of_nonneg_right (scaled_volatility C v x) (C.nonneg x))

variable {Ξ : Type*} [MeasurableSpace Ξ] {m : Measure Ξ} [IsFiniteMeasure m]

def scalar_control {F : Information Ξ} {Z : Lp ℝ 2 m} {a A : ℝ} {tail : ℝ → ℝ}
    (C : Clock μ) {f : Ω → Ξ} (hf : MeasurePreserving f ν m)
    (Y : Lp ℝ 2 ν) (b v : ℝ → Lp ℝ 2 ν)
    (h : Representation C (F.past m) (observation hf) Y (unit ν) Z
      (accelerated C.P b) (response C (accelerated C.Q v)))
    (hzero : ∀ᵐ x ∂μ, C.p x = 0 → C.Q x = 0)
    (hi : AEStronglyMeasurable (cost C (accelerated C.P b) (accelerated C.Q v)) μ)
    (ha : 0 ≤ a)
    {w : ℝ → ℝ} (hw : Integrable w μ)
    (hc : ∀ᵐ x ∂μ, a*(‖b x‖^2+C.Q x/C.p x*‖v x-unit ν‖^2) ≤ w x)
    (hu : (∫ x, w x ∂μ) ≤ A)
    (ht : ∀ r ∈ Set.Icc (0:ℝ) 1, (∫ x in {x | r < C.t x}, w x ∂μ) ≤ tail r) :
    Realization F Z a A tail μ ν Y 0 where
  C := C
  f := f
  preserves := hf
  b := accelerated C.P b
  v := accelerated C.Q v
  representation := by simpa using h
  flat := by
    apply Eventually.of_forall
    intro x hx
    rw [accelerated,hx,Real.sqrt_zero,zero_smul]
    exact Lp.coeFn_zero ℝ 2 ν
  zero := by
    filter_upwards [hzero] with x hx
    intro hz
    rw [accelerated,hx hz,Real.sqrt_zero,zero_smul]
    filter_upwards [Lp.coeFn_zero ℝ 2 ν] with ω hω
    exact hω.ge
  measurable := hi
  w := w
  integrable := hw
  charge := by
    filter_upwards [hc] with x hx
    exact (mul_le_mul_of_nonneg_left (scalar_cost C b v x) ha).trans hx
  total := hu
  remaining := ht

end RegularCapacity.Projection
end
