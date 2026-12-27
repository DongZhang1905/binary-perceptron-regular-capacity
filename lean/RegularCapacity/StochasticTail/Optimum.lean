import RegularCapacity.StochasticTail.Moment
import RegularCapacity.Carry.Optimum
import RegularCapacity.Protection.Excess
import RegularCapacity.Truncated.Buffer

/-!
# A sharp subgaussian bound for the terminal row of an optimizer
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.StochasticTail

open MeasureTheory Filter Topology Set
open ProbabilityTheory Stochastic Predictable
open MathFin MathFin.ItoIntegralCLM MathFin.FilteredIto.CommonPredictable
open MathFin.FilteredIto.CommonL2
open Real (exp)
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : NNReal → Ω → ℝ} (H : IsPreBrownianReal B μ)
  {f g : Integrand H} {s t u : NNReal} {c : Ω → ℝ} {r : ℝ}
open RegularCapacity.Positive Carry Projection
open scoped Real
variable {P : Columns.Path} {x v b L : ℝ} {Y : Lp ℝ 2 μ}

def unit : Integrand H :=
  block μ (show (0:NNReal) ≤ 1 by norm_num) (le_refl 1) (MeasurableSet.univ (α := Ω))

theorem unit_eq : ⇑(unit H) =ᵐ[ν H] (fun _ => (1:ℝ)) := by
  let : MeasurableSpace (NNReal × Ω) := (past H).predictable
  refine (block_eq _ _ _).trans ?_
  filter_upwards [ae_fst_mem_Ioc_trimMeasureT (μ := μ) 1 (past H)] with z hz
  exact indicator_of_mem (show z ∈ Ioc 0 1 ×ˢ (univ : Set Ω) from ⟨hz,mem_univ _⟩) _

theorem integral_unit : ⇑(ito H (unit H)) =ᵐ[μ] ⇑(endpoint H) := by
  refine (step_integral H _ _ _).trans ?_
  filter_upwards [(motionPath H).eval_zero_ae_eq_zero,
    (endpoint_ae H).trans (H.mk_ae_eq 1).symm] with ω hz he
  change path H 0 ω = 0 at hz
  simp [hz,he,path] at *

theorem shift (x : ℝ) (f : Integrand H) :
    ⇑(endpoint H + correction H x f) =ᵐ[μ] fun ω => x + ito H (unit H + f) ω := by
  rw [map_add]
  have hw := represented H x f
  rw [Represents,mean] at hw
  filter_upwards [hw,integral_unit H,Lp.coeFn_add (ito H (unit H)) (ito H f),
    Lp.coeFn_add (endpoint H) (correction H x f)] with ω hd hu hi he
  rw [he,Pi.add_apply,hd,hi,Pi.add_apply,hu]
  ring

theorem volatility (hc : Feasible H Canonical.value P x f) :
    ∀ᵐ z ∂ν H, (unit H + f : Integrand H) z ∈ Icc (0:ℝ) 1 := by
  have h := Stochastic.bounded H (optimum_of_feasible H hc) (represented H x f)
  filter_upwards [h,unit_eq H,Lp.coeFn_add (unit H) f] with z hz hu he
  rw [he,Pi.add_apply,hu]
  exact ⟨by linarith [hz.1],by linarith [hz.2]⟩

theorem mean_bound (hc : Feasible H Canonical.value P x f) :
    Canonical.value * x^2 ≤ 1 := by
  have h := hc.total.trans (Remaining.capacity_bound P (left_mem_Icc.mpr zero_le_one))
  unfold Carry.rate at h
  rw [integral_const_mul,← Carry.total,sub_zero] at h
  exact (le_add_of_nonneg_right (mul_nonneg Canonical.maximum.1.1.le (sq_nonneg _))).trans h

theorem mean_le (hc : Feasible H Canonical.value P x f) (hb : 1/2 ≤ b)
    (ha : b^2 ≤ Canonical.value) : x ≤ 2 := by
  have h : 1/4 ≤ Canonical.value := le_trans (by nlinarith only [hb]) ha
  nlinarith only [(mul_le_mul_of_nonneg_right h (sq_nonneg x)).trans (mean_bound H hc)]

theorem tail (hc : Feasible H Canonical.value P x f) (hv : 0 ≤ v) :
    μ.real {ω | x+v ≤ (endpoint H + correction H x f) ω} ≤ exp (-(v^2)/2) := by
  have h := (subgaussian H (volatility H hc)).measure_ge_le hv
  rw [NNReal.coe_one,mul_one] at h
  apply le_trans (le_of_eq (measureReal_congr ?_)) h
  filter_upwards [shift H x f] with ω hw
  simp only [hw,add_le_add_iff_left]

end RegularCapacity.StochasticTail
end

/-!
# Squared overshoot and a polynomial truncation bound
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.StochasticTail

open MeasureTheory Filter Topology Set
open ProbabilityTheory Stochastic Predictable
open MathFin MathFin.ItoIntegralCLM MathFin.FilteredIto.CommonPredictable
open MathFin.FilteredIto.CommonL2
open Real (exp)
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : NNReal → Ω → ℝ} (H : IsPreBrownianReal B μ)
  {f g : Integrand H} {s t u : NNReal} {c : Ω → ℝ} {r : ℝ}
open RegularCapacity.Positive Carry Projection
open scoped Real
variable {P : Columns.Path} {x v b L : ℝ} {Y : Lp ℝ 2 μ}

def truncate (Y : Lp ℝ 2 μ) (L : ℝ) := Y ⊓ Lp.const 2 μ L

theorem truncate_ae (Y : Lp ℝ 2 μ) (L : ℝ) :
    ⇑(truncate Y L) =ᵐ[μ] fun ω => min (Y ω) L := by
  filter_upwards [Lp.coeFn_inf Y (Lp.const 2 μ L),Lp.coeFn_const 2 μ L] with ω he hc
  rw [truncate,he,Pi.inf_apply,hc]
  rfl

theorem box (hY : GridGame.Up Y) (hL : 0 ≤ L) :
    truncate Y L ∈ Truncated.Box μ L := by
  apply Truncated.box_iff.mpr
  filter_upwards [truncate_ae Y L,hY] with ω he h
  rw [he]
  exact ⟨le_min h hL,min_le_right _ _⟩

theorem point (hv : 0 < v) (hL : x+v ≤ L) (y : ℝ) :
    (x+y-min (x+y) L)^2 ≤ (3/(4*v))^2 * exp (-(v^2)) * exp (v*y) := by
  have h := Protection.point (r := 1) one_pos hv (-y)
  rw [one_mul,neg_neg,mul_one,div_one,neg_mul_neg] at h
  apply le_trans _ h
  apply pow_le_pow_left₀ (sub_nonneg.mpr (min_le_left _ _))
  rcases le_total (x+y) L with h|h
  · rw [min_eq_left h,sub_self]
    exact sub_nonneg.mpr (le_max_left _ _)
  rw [min_eq_right h]
  linarith only [hL,le_max_right v y]

theorem excess (hc : Feasible H Canonical.value P x f) (hv : 0 < v) (hL : x+v ≤ L) :
    let Y := endpoint H + correction H x f
    ‖Y-truncate Y L‖ ≤ 3/(4*v)*exp (-(v^2)/4) := by
  intro Y
  let g := unit H + f
  obtain ⟨hi,hb⟩ := moment H (volatility H hc) v
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 3/(4*v)*exp (-(v^2)/4))).mp
  rw [norm_sq]
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    (hi.const_mul ((3/(4*v))^2 * exp (-(v^2)))) ?_).trans ?_
  · filter_upwards [Lp.coeFn_sub Y (truncate Y L),truncate_ae Y L,shift H x f] with ω hw he hy
    change Y ω = _ at hy
    simp only [hw,Pi.sub_apply,he,hy]
    exact point hv hL _
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq ?_
  rw [mul_pow,sq (exp _),← Real.exp_add,mul_assoc,← Real.exp_add]
  congr 2
  ring

theorem scale {m : ℝ} (hm : 1 ≤ m) (hv : 8*m ≤ v) :
    3/(4*v)*exp (-(v^2)/4) ≤ (m^10)⁻¹ := by
  have hv' : 0 < v := by linarith
  have hv'' : 3/(4*v) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  refine (mul_le_of_le_one_left (Real.exp_pos _).le hv'').trans ?_
  rw [neg_div,Real.exp_neg]
  apply (inv_le_inv₀ (Real.exp_pos _) (by positivity : 0 < m^10)).mpr
  have he := Real.add_one_le_exp m
  refine (pow_le_pow_left₀ (by linarith : 0 ≤ m) (by linarith : m ≤ exp m) 10).trans ?_
  rw [← Real.exp_nat_mul,Real.exp_le_exp]
  norm_num
  nlinarith only [hm,hv,sq_nonneg (v-4),sq_nonneg (m-1),mul_self_le_mul_self (by linarith) hv]

end RegularCapacity.StochasticTail
end
