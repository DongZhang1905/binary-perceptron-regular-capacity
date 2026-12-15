import RegularCapacity.Positive.Gaussian
import RegularCapacity.Positive.Times
import RegularCapacity.Projection.Coupling

/-!
# One correction increment

Add the larger of a deterministic level divided by δ and the negative Brownian
increment. Only the excess over the level can contribute to an
unrevealed prediction error.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Positive

open MeasureTheory Set Filter Topology
open Projection ProbabilityTheory

theorem above_level {a : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    a^4*(max a (-x)-a)^2 ≤ x^6 := by
  rcases le_total (-x) a with h|h
  · rw [max_eq_left h,sub_self,zero_pow (by norm_num),mul_zero]
    exact by positivity
  rw [max_eq_right h]
  calc
    _ ≤ (-x)^4*(-x)^2 := mul_le_mul (pow_le_pow_left₀ ha h _)
      (pow_le_pow_left₀ (sub_nonneg.mpr h) (sub_le_self _ ha) _) (sq_nonneg _)
      (by positivity)
    _ = _ := by ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {B : NNReal → Ω → ℝ}

def increment (B : NNReal → Ω → ℝ) (n : ℕ) := B (clock (n+1)) - B (clock n)
def pay (B : NNReal → Ω → ℝ) (δ : ℝ) (n : ℕ) (ω : Ω) := max (level n/δ) (-increment B n ω)

omit [IsProbabilityMeasure μ] in
theorem inc_law (H : IsPreBrownianReal B μ) (n : ℕ) :
    HasLaw (increment B n) (gaussianReal 0 (nndist (clock (n+1) : ℝ) (clock n : ℝ))) μ :=
  H.hasLaw_sub _ _

theorem pay_sq (H : IsPreBrownianReal B μ) (δ : ℝ) (n : ℕ) : MemLp (pay B δ n) 2 μ :=
  (memLp_const (level n/δ)).sup ((inc_law H n).hasGaussianLaw.memLp (by norm_num)).neg

def step (H : IsPreBrownianReal B μ) (δ : ℝ) (n : ℕ) : Lp ℝ 2 μ := (pay_sq H δ n).toLp _

theorem step_ae (H : IsPreBrownianReal B μ) (δ : ℝ) (n : ℕ) :
    ⇑(step H δ n) =ᵐ[μ] pay B δ n := (pay_sq H δ n).coeFn_toLp

omit [IsProbabilityMeasure μ] in
theorem sixth_integrable (H : IsPreBrownianReal B μ) (n : ℕ) :
    Integrable (fun ω => (increment B n ω)^6) μ := by
  have ht : MemLp (increment B n) (↑(6:ℕ)) μ :=
    (inc_law H n).hasGaussianLaw.memLp (by norm_num)
  have he (x : ℝ) : ‖x‖^6 = x^6 := by
    rw [Real.norm_eq_abs,← show (2:ℕ)*3 = 6 from rfl,pow_mul,sq_abs,pow_mul]
  simpa only [he] using ht.integrable_norm_pow (by norm_num)

omit [IsProbabilityMeasure μ] in
theorem sixth_bound (H : IsPreBrownianReal B μ) (n : ℕ) :
    (∫ ω, (increment B n ω)^6 ∂μ) ≤ 15*width n^3 := by
  have hh := (inc_law H n).integral_comp (f := fun x => x^6) (by fun_prop)
  rw [sixth_moment] at hh
  exact hh.le.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (NNReal.coe_nonneg _) (increment_size n) _) (by norm_num))

theorem step_sub (H : IsPreBrownianReal B μ) {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    ‖step H δ n-Lp.const 2 μ (level n/δ)‖ ≤ δ^2*(4*width n) := by
  let D := step H δ n-Lp.const 2 μ (level n/δ)
  have hb : (level n/δ)^4 * ‖D‖^2 ≤ 15*width n^3 := by
    rw [norm_sq,← integral_const_mul]
    apply le_trans _ (sixth_bound H n)
    apply integral_mono_ae ((Lp.memLp D).integrable_sq.const_mul _)
      (sixth_integrable H n)
    filter_upwards [step_ae H δ n,Lp.coeFn_const 2 μ (level n/δ),
      Lp.coeFn_sub (step H δ n) (Lp.const 2 μ (level n/δ))] with ω he hc hs
    dsimp only [D]
    rw [hs,Pi.sub_apply,he,hc,Function.const_apply]
    exact above_level (div_nonneg (level_pos n).le hδ.le) _
  have hw := width_pos n
  rw [div_pow,level_fourth] at hb
  apply (sq_le_sq₀ (norm_nonneg D) (by positivity : 0 ≤ δ^2*(4*width n))).mp
  apply le_of_mul_le_mul_left _ (by positivity : 0 < width n / δ^4)
  apply hb.trans
  field_simp
  norm_num
end RegularCapacity.Positive
end
