import RegularCapacity.Projection.Clocks
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Coupling to a Brownian noise coordinate

The coefficient theta multiplies the row noise, and the nonnegative
complement multiplies independent noise. The effective covariance
coefficient is the smaller of the standard deviation and the target
square root. We compute the L² norm of the resulting shortfall exactly.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Projection

open MeasureTheory Filter Topology

open scoped InnerProductSpace

def theta (q v : ℝ) := min (√q) v/v

def complement (q v : ℝ) := √(1-theta q v^2)

theorem theta_bounds {v : ℝ} (hv : 0 ≤ v) (q : ℝ) :
    theta q v ∈ Set.Icc (0:ℝ) 1 := by
  rcases hv.eq_or_lt with h|h
  · simp [theta,← h]
  exact ⟨div_nonneg (le_min (Real.sqrt_nonneg _) hv) hv,
    (div_le_one h).mpr (min_le_right _ _)⟩

theorem coupled_variance {q v : ℝ} (hq : 0 ≤ q) (hv : 0 ≤ v) :
    (√q*theta q v)^2 + (√q*complement q v)^2 = q := by
  obtain ⟨h₀,h₁⟩ := theta_bounds hv q
  have hp : 0 ≤ 1-theta q v^2 := by nlinarith
  rw [mul_pow,mul_pow,Real.sq_sqrt hq,complement,Real.sq_sqrt hp]
  ring

theorem coupled_response {v : ℝ} (hv : 0 ≤ v) (q : ℝ) :
    theta q v*v = min (√q) v := by
  rcases hv.eq_or_lt with h|h
  · simp [← h,Real.sqrt_nonneg]
  exact div_mul_cancel₀ _ h.ne'

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
variable {μ : Measure ℝ} {C : Clock μ}

def unit (ν : Measure Ω) [IsFiniteMeasure ν] := Lp.const 2 ν (1:ℝ)

def response (C : Clock μ) (v : ℝ → Lp ℝ 2 ν) (x : ℝ) :=
  ((√(C.Q x)) • unit ν) ⊓ v x

theorem response_ae (C : Clock μ) (v : ℝ → Lp ℝ 2 ν) (x : ℝ) :
    ∀ᵐ ω ∂ν, response C v x ω = min (√(C.Q x)) (v x ω) := by
  filter_upwards [Lp.coeFn_inf ((√(C.Q x)) • unit ν) (v x),
    Lp.coeFn_smul (√(C.Q x)) (unit ν),Lp.coeFn_const 2 ν (1:ℝ)]
    with ω hin hs hu
  rw [response,hin,Pi.inf_apply,hs,Pi.smul_apply,unit,hu,Function.const_apply,
    smul_eq_mul,mul_one]

theorem shortfall_ae (C : Clock μ) (v : ℝ → Lp ℝ 2 ν) (x : ℝ) :
    ∀ᵐ ω ∂ν, shortfall C (unit ν) (response C v) x ω =
      max 0 (√(C.Q x)-v x ω) := by
  filter_upwards [response_ae C v x,Lp.coeFn_sub ((√(C.Q x)) • unit ν) (response C v x),
    Lp.coeFn_smul (√(C.Q x)) (unit ν),Lp.coeFn_const 2 ν (1:ℝ)] with ω hr hh hs hu
  rw [shortfall,hh,Pi.sub_apply,hr,hs,Pi.smul_apply,unit,hu,Function.const_apply,
    smul_eq_mul,mul_one]
  rcases le_total (√(C.Q x)) (v x ω) with he|he
  · rw [min_eq_left he,sub_self,max_eq_left (sub_nonpos.mpr he)]
  · rw [min_eq_right he,max_eq_right (sub_nonneg.mpr he)]

omit [IsFiniteMeasure ν] in
theorem norm_sq (v : Lp ℝ 2 ν) : ‖v‖^2 = ∫ ω, (v ω)^2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun _ => by simp [sq])

theorem shortfall_energy (C : Clock μ) (v : ℝ → Lp ℝ 2 ν) (x : ℝ) :
    ‖shortfall C (unit ν) (response C v) x‖^2 =
      ∫ ω, (max 0 (√(C.Q x)-v x ω))^2 ∂ν := by
  rw [norm_sq]
  apply integral_congr_ae
  filter_upwards [shortfall_ae C v x] with ω h
  simp only [h]

theorem price_eq (C : Clock μ) (b v : ℝ → Lp ℝ 2 ν) (x : ℝ) :
    price C b (shortfall C (unit ν) (response C v)) x =
      (∫ ω, (b x ω)^2 ∂ν)/C.P x +
      (∫ ω, (max 0 (√(C.Q x)-v x ω))^2 ∂ν)/C.p x := by
  rw [price,shortfall_energy,norm_sq]

theorem admissible (b v : ℝ → Lp ℝ 2 ν)
    (hb : ∀ᵐ x ∂μ, C.P x = 0 → ∀ᵐ ω ∂ν, b x ω = 0)
    (hv : ∀ᵐ x ∂μ, C.p x = 0 → ∀ᵐ ω ∂ν, √(C.Q x) ≤ v x ω)
    (hi : Integrable (fun x => (∫ ω, (b x ω)^2 ∂ν)/C.P x +
      (∫ ω, (max 0 (√(C.Q x)-v x ω))^2 ∂ν)/C.p x) μ) :
    Admissible C b (shortfall C (unit ν) (response C v)) := by
  constructor
  · filter_upwards [hb] with x hx
    intro hz
    apply Lp.ext
    apply EventuallyEq.trans _ (Lp.coeFn_zero ℝ 2 ν).symm
    exact hx hz
  · filter_upwards [hv] with x hx
    intro hz
    apply Lp.ext
    apply EventuallyEq.trans _ (Lp.coeFn_zero ℝ 2 ν).symm
    filter_upwards [hx hz,shortfall_ae C v x] with ω hw he
    rw [he,max_eq_left (sub_nonpos.mpr hw)]
    rfl
  · exact hi.congr (Eventually.of_forall fun x => (price_eq C b v x).symm)

end RegularCapacity.Projection
end
