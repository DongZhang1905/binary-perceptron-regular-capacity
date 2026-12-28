import RegularCapacity.Warp.Sign
import RegularCapacity.Warp.Head
import RegularCapacity.Endpoint.Wrapping
import RegularCapacity.Bridge.Product

/-!
# Mean speed and quadratic density of a Brownian terminal payoff
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Pulse

open MeasureTheory Filter Topology Set
open ProbabilityTheory ScalarClock
open Stochastic (Integrand ito)
open scoped InnerProductSpace
open MathFin.FilteredIto.CommonPredictable
open Noise (Space head)
open Warp (Clock)
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : NNReal → Ω → ℝ} (H : IsPreBrownianReal W μ) {s t : ℝ}
variable (f : Integrand H)

def mean (t : ℝ) := ∫ ω, f (t.toNNReal,ω) ∂μ

omit [IsProbabilityMeasure μ] in
theorem eval_meas :
    Measurable (fun z : ℝ × Ω => f (z.1.toNNReal,z.2)) :=
  ((Lp.stronglyMeasurable f).measurable.mono (Stochastic.past H).predictable_le_prod le_rfl).comp
    ((measurable_fst.real_toNNReal).prodMk measurable_snd)

theorem mean_meas : Measurable (mean H f) :=
  Bridge.meas_marginal μ (eval_meas H f)

theorem density_meas : Measurable (Carry.density H f) :=
  Bridge.meas_marginal μ ((eval_meas H f).pow_const 2)

theorem mean_sq :
    ∀ᵐ t ∂timeMeasure, mean H f t ^ 2 ≤ Carry.density H f t := by
  filter_upwards [ScalarTest.fiber_ae H f] with t ht
  have hs := (Lp.memLp (ScalarTest.fiber H f t)).ae_eq ht
  have hp := (abs_integral_le_integral_abs (μ := μ)
    (f := fun ω => f (t.toNNReal,ω))).trans (Endpoint.mean_abs_le hs)
  have he := (Real.le_sqrt (abs_nonneg _) (integral_nonneg fun _ => sq_nonneg _)).mp hp
  rw [sq_abs] at he
  exact he

theorem mean_mem : MemLp (mean H f) 2 timeMeasure := by
  have hm : AEStronglyMeasurable (mean H f) timeMeasure := (mean_meas H f).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq hm).mpr
  refine (ScalarTest.integrable H f).mono' ((mean_meas H f).pow_const 2).aestronglyMeasurable ?_
  filter_upwards [mean_sq H f] with t ht
  rwa [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]

def first : Space := (mean_mem H f).toLp _

theorem first_ae : ⇑(first H f) =ᵐ[timeMeasure] mean H f := MemLp.coeFn_toLp _

theorem deterministic_slice (u : Space) :
    ∀ᵐ t ∂timeMeasure, ⇑(ScalarTest.fiber H (Noise.deterministic H u) t) =ᵐ[μ]
      fun _ => u t := by
  filter_upwards [ScalarTest.fiber_ae H (Noise.deterministic H u),
    ScalarRow.slice H (R := fun z => Noise.deterministic H u z = u z.1)
      (Noise.deterministic_ae H u),domain] with t ht he hu
  filter_upwards [ht,he] with ω hω hw
  rw [hω,hw,Real.coe_toNNReal _ hu.1]

theorem covariance (u : Space) :
    ⟪first H f,u⟫_ℝ = ⟪ito H f,Noise.integrate H u⟫_ℝ := by
  change _ = ⟪ito H f,ito H (Noise.deterministic H u)⟫_ℝ
  rw [Stochastic.scalar,← (ScalarTest.bracket H f (Noise.deterministic H u)).2,
    Response.pairing (first_ae H f) (W := u) .rfl]
  refine integral_congr_ae ?_
  filter_upwards [ScalarTest.fiber_ae H f,deterministic_slice H u] with t ht hu
  rw [Response.pairing ht hu,integral_mul_const]
  rfl

end RegularCapacity.Pulse
end

/-!
# Balanced signs, the induced martingale, and its cumulative variance
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Pulse

open MeasureTheory Filter Topology Set
open ProbabilityTheory ScalarClock
open Stochastic (Integrand ito)
open scoped InnerProductSpace
open MathFin.FilteredIto.CommonPredictable
open Noise (Space head)
open Warp (Clock)
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : NNReal → Ω → ℝ} (H : IsPreBrownianReal W μ) {s t : ℝ}

/-- One branch after conditioning on an independent initial seed. -/
structure Trial (μ : Measure Ω) where
  path : NNReal → Ω → ℝ
  valid : IsPreBrownianReal path μ
  X : Lp ℝ 2 μ
  known : X ∈ (Bridge.filtration valid).space 1
  sign : ∀ᵐ ω ∂μ, X ω ∈ ({-1,1} : Set ℝ)
  centered : (∫ ω, X ω ∂μ) = 0

namespace Trial

variable (T : Trial μ)

theorem unit : ‖T.X‖^2 = 1 := by
  rw [Projection.norm_sq]
  have he : (fun ω => T.X ω ^ 2) =ᵐ[μ] fun _ => (1:ℝ) := by
    filter_upwards [T.sign] with ω hω
    rcases hω with h|h
    · rw [h]
      norm_num
    rw [show T.X ω = 1 from h,one_pow]
  rw [integral_congr_ae he]
  simp

theorem exists_rep : ∃ f : Integrand T.valid, T.X = ito T.valid f := by
  obtain ⟨x,f,hf⟩ := ScalarTest.test_of_mem T.known
  have he := T.centered
  rw [hf,Carry.mean] at he
  refine ⟨f,?_⟩
  rw [hf,Carry.correction,he,map_zero,zero_add]

def w := T.exists_rep.choose

theorem rep : T.X = ito T.valid T.w := T.exists_rep.choose_spec

def speed := first T.valid T.w

theorem cov (u : Space) :
    ⟪T.speed,u⟫_ℝ = ⟪T.X,Noise.integrate T.valid u⟫_ℝ := by
  rw [speed,covariance,← T.rep]

theorem total : (∫ t, Carry.density T.valid T.w t ∂timeMeasure) = 1 := by
  have he := T.unit
  rw [T.rep,Stochastic.norm,Carry.total] at he
  exact he

def clock : Clock where
  d := Carry.density T.valid T.w
  nonneg _ := integral_nonneg fun _ => sq_nonneg _
  measurable := density_meas _ _
  integrable := ScalarTest.integrable _ _
  total := T.total

theorem square : ∀ᵐ t ∂timeMeasure, T.speed t ^ 2 ≤ T.clock.d t := by
  filter_upwards [first_ae T.valid T.w,mean_sq T.valid T.w] with t he ht
  change first T.valid T.w t ^ 2 ≤ _
  rw [he]
  exact ht

def state (t : ℝ) := (Bridge.filtration T.valid).predict t T.X

theorem energy (ht : t ∈ Icc (0:ℝ) 1) :
    ‖T.state t‖^2 = T.clock.time t := by
  have hr : ‖(Bridge.filtration T.valid).residual t T.X‖^2 =
      ∫ r in Ioi t, T.clock.d r ∂timeMeasure := by
    rw [T.rep,Noise.tail ht,Slack.tail,intervalIntegral.integral_of_le ht.2]
    exact Carry.remaining_energy T.valid
      (show (⟨t,ht.1⟩:NNReal) ≤ 1 from ht.2) _
  have he := Bridge.energy_decomp (Bridge.filtration T.valid) t T.X
  rw [hr,T.unit] at he
  have hh := integral_add_compl (s := Iic t) measurableSet_Iic T.clock.integrable
  rw [compl_Iic,T.clock.total] at hh
  change ‖(Bridge.filtration T.valid).predict t T.X‖^2 = ∫ r in Iic t, T.clock.d r ∂timeMeasure
  linarith only [he,hh]

theorem distance (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖T.state s - T.state t‖^2 = |T.clock.time s - T.clock.time t| := by
  have ho (a b : ℝ) (hab : a ≤ b) :
      ‖T.state a - T.state b‖^2 = ‖T.state b‖^2 - ‖T.state a‖^2 := by
    rw [norm_sub_rev]
    have he := Bridge.energy_decomp (Bridge.filtration T.valid) a (T.state b)
    have hp : (Bridge.filtration T.valid).predict a (T.state b) = T.state a :=
      Bridge.tower _ hab _
    rw [Projection.Past.residual,hp] at he
    exact eq_sub_of_add_eq he
  rcases le_total s t with h|h
  · rw [ho _ _ h,T.energy hs,T.energy ht,abs_of_nonpos (sub_nonpos.mpr (T.clock.monotone h))]
    ring
  rw [norm_sub_rev,ho _ _ h,T.energy hs,T.energy ht,abs_of_nonneg (sub_nonneg.mpr (T.clock.monotone h))]

end Trial

end RegularCapacity.Pulse
end
