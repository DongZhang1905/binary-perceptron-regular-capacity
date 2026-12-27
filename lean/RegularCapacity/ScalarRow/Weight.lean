import RegularCapacity.ScalarClock.Charge
import MathFin.Probability.Brownian.Ito.ItoIntegralLocality

/-!
# Bounded deterministic multipliers on the predictable space
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.ScalarRow

open MeasureTheory Filter Topology Set
open ProbabilityTheory Projection
open Stochastic (Integrand)
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {W : NNReal → Ω → ℝ} (H : IsPreBrownianReal W μ)
  {P : Columns.Path} {x Q t : ℝ} {f : Integrand H} {p : ℝ → ℝ}
open ScalarClock
open Stochastic (ito integralAt)
open scoped InnerProductSpace
open MathFin.FilteredIto.CommonPredictable
variable {g : Integrand H} {s : ℝ}

structure Weight where
  val : ℝ → ℝ
  measurable : Measurable val
  bounds : ∀ r, val r ∈ Icc (0:ℝ) 1

theorem time_measurable :
    Measurable[(Stochastic.past H).predictable] (fun z : NNReal × Ω => (z.1:ℝ)) := by
  let : MeasurableSpace (NNReal × Ω) := (Stochastic.past H).predictable
  have hh : Measurable (Prod.fst : NNReal × Ω → NNReal) := by
    apply measurable_of_Iic
    intro r
    have he : Prod.fst ⁻¹' Iic r = ({⊥} ×ˢ (univ : Set Ω)) ∪ (Ioc 0 r ×ˢ univ) := by
      ext ⟨a,b⟩
      simp only [mem_preimage,mem_Iic,mem_union,mem_prod,mem_univ,and_true,mem_singleton_iff,
        mem_Ioc,NNReal.bot_eq_zero]
      rcases eq_or_lt_of_le (show 0 ≤ a by positivity) with h|h
      · simp [← h]
      simp [h.ne',h]
    rw [he]
    exact (measurableSet_predictable_singleton_bot_prod
      (𝓕 := Stochastic.past H) MeasurableSet.univ).union
        (measurableSet_predictable_Ioc_prod 0 r MeasurableSet.univ)
  exact NNReal.continuous_coe.measurable.comp hh

theorem mem (w : Weight) (f : Integrand H) :
    MemLp (fun z => w.val z.1 * f z) 2 (Stochastic.ν H) := by
  let : MeasurableSpace (NNReal × Ω) := (Stochastic.past H).predictable
  refine (Lp.memLp f).mono
    (((w.measurable.comp (time_measurable H)).mul
      (Lp.stronglyMeasurable f).measurable).aestronglyMeasurable) (Eventually.of_forall ?_)
  intro z
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (w.bounds _).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (w.bounds _).2

def multiply (w : Weight) (f : Integrand H) : Integrand H :=
  (mem H w f).toLp _

theorem multiply_ae (w : Weight) (f : Integrand H) :
    ⇑(multiply H w f) =ᵐ[Stochastic.ν H] fun z => w.val z.1 * f z :=
  (mem H w f).coeFn_toLp

end RegularCapacity.ScalarRow
end

/-!
# Time slices and the quadratic price of a predictable multiplier
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.ScalarRow

open MeasureTheory Filter Topology Set
open ProbabilityTheory Projection
open Stochastic (Integrand)
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : NNReal → Ω → ℝ} (H : IsPreBrownianReal W μ)
  {P : Columns.Path} {x Q t : ℝ} {f : Integrand H} {p : ℝ → ℝ}
open ScalarClock
open Stochastic (ito integralAt)
open scoped InnerProductSpace
open MathFin.FilteredIto.CommonPredictable
variable {g : Integrand H} {s : ℝ}

theorem slice {R : NNReal × Ω → Prop} (he : ∀ᵐ z ∂Stochastic.ν H, R z) :
    ∀ᵐ r ∂timeMeasure, ∀ᵐ ω ∂μ, R (r.toNNReal,ω) := by
  rw [timeMeasure,← Carry.time_law,MathFin.ItoIntegralL2.measurableEmbedding_nnrealCoe.ae_map_iff]
  simp only [Real.toNNReal_coe]
  exact Measure.ae_ae_of_ae_prod (ae_of_ae_trim (Stochastic.past H).predictable_le_prod he)

theorem density (w : Weight) (f : Integrand H) :
    ∀ᵐ r ∂timeMeasure, Carry.density H (multiply H w f) r =
      w.val r ^ 2 * Carry.density H f r := by
  filter_upwards [slice H (multiply_ae H w f),domain] with r he hr
  rw [Carry.density,Carry.density,← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [he] with ω hω
  simp only [hω,mul_pow,Real.coe_toNNReal _ hr.1]

omit [IsProbabilityMeasure μ] in
theorem contraction (w : Weight)
    (hf : ∀ᵐ z ∂Stochastic.ν H, f z ∈ Icc (-1:ℝ) 0) :
    ∀ᵐ z ∂Stochastic.ν H, 1 + multiply H w f z ∈ Icc (0:ℝ) 1 := by
  filter_upwards [multiply_ae H w f,hf] with z he hz
  rw [he]
  obtain ⟨ha,hb⟩ := w.bounds z.1
  exact ⟨by linarith only [hz.1,mul_le_mul_of_nonpos_right hb hz.2],
    by linarith only [mul_nonpos_of_nonneg_of_nonpos ha hz.2]⟩

end RegularCapacity.ScalarRow
end

/-!
# A forecast as an Itô integral stopped at a deterministic time
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.ScalarRow

open MeasureTheory Filter Topology Set
open ProbabilityTheory Projection
open Stochastic (Integrand)
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : NNReal → Ω → ℝ} (H : IsPreBrownianReal W μ)
  {P : Columns.Path} {x Q t : ℝ} {f : Integrand H} {p : ℝ → ℝ}
open ScalarClock
open Stochastic (ito integralAt)
open scoped InnerProductSpace
open MathFin.FilteredIto.CommonPredictable
variable {g : Integrand H} {s : ℝ}

def through (r : ℝ) : Weight where
  val := (Iic r).indicator (fun _ => (1:ℝ))
  measurable := measurable_const.indicator measurableSet_Iic
  bounds u := by by_cases h : u ≤ r <;> simp [h]

theorem stop (hr : t ∈ Icc (0:ℝ) 1) (f : Integrand H) :
    integralAt H t.toNNReal f = ito H (multiply H (through t) f) := by
  have ht : t.toNNReal ≤ 1 := by simpa using Real.toNNReal_le_toNNReal hr.2
  let d := multiply H (through t) f
  have hz : integralAt H t.toNNReal (f-d) = 0 := by
    apply MathFin.itoProcessCLM_eq_zero_of_vanishes_before (Stochastic.motionPath H) 1 _
      ht H.measurable_mk
    filter_upwards [Lp.coeFn_sub f d,multiply_ae H (through t) f] with z he hd
    intro hu
    have h : (z.1:ℝ) ≤ t := by
      simpa [Real.coe_toNNReal _ hr.1] using NNReal.coe_le_coe.mpr hu
    erw [he,Pi.sub_apply,hd]
    simp [through,h]
  rw [map_sub,sub_eq_zero] at hz
  rw [hz]
  symm
  apply MathFin.itoIntegralCLM_eq_itoProcessCLM_of_vanishes_after (Stochastic.motionPath H) 1 _
    ht H.measurable_mk
  filter_upwards [multiply_ae H (through t) f] with z he
  intro hu
  have h : t < (z.1:ℝ) := by
    simpa [Real.coe_toNNReal _ hr.1] using NNReal.coe_lt_coe.mpr hu
  erw [he]
  simp [through,not_le.mpr h]

theorem forecast_eq (hr : t ∈ Icc (0:ℝ) 1) (x : ℝ) (f : Integrand H) :
    forecast H x f t = Carry.correction H x (multiply H (through t) f) := by
  have ht : t.toNNReal ≤ 1 := by simpa using Real.toNNReal_le_toNNReal hr.2
  have he := Stochastic.predict H ht (Carry.represented H x f)
  rw [Carry.mean,Real.coe_toNNReal _ hr.1,stop H hr] at he
  apply Lp.ext
  exact he.trans (((Lp.coeFn_const 2 μ x).add (EventuallyEq.rfl)).symm.trans
    (Lp.coeFn_add _ _).symm)

end RegularCapacity.ScalarRow
end

/-!
# Continuity in mean square for arbitrary predictable integrands
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.ScalarRow

open MeasureTheory Filter Topology Set
open ProbabilityTheory Projection
open Stochastic (Integrand)
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : NNReal → Ω → ℝ} (H : IsPreBrownianReal W μ)
  {P : Columns.Path} {x Q t : ℝ} {f : Integrand H} {p : ℝ → ℝ}
open ScalarClock
open Stochastic (ito integralAt)
open scoped InnerProductSpace
open MathFin.FilteredIto.CommonPredictable
variable {g : Integrand H} {s : ℝ}

theorem residual_cont (x : ℝ) (f : Integrand H) :
    ContinuousOn (fun t => ‖(Bridge.filtration H).residual t (Carry.correction H x f)‖^2)
      (Icc (0:ℝ) 1) := by
  have hc := intervalIntegral.continuousOn_primitive_interval_left
    ((intervalIntegrable_iff' (a := 0) (b := 1) (μ := volume)
      (f := Carry.rate H 1 f) (by finiteness)).mp (Carry.integrable H 1 f))
  rw [uIcc_of_le zero_le_one] at hc
  refine hc.congr fun t ht => ?_
  simpa only [intervalIntegral.integral_of_le ht.2,one_mul] using
    Carry.residual_identity H x 1 f ht

theorem forecast_cont (x : ℝ) (f : Integrand H) :
    ContinuousOn (forecast H x f) (Icc (0:ℝ) 1) := by
  intro t ht
  have ha := (residual_cont H x f t ht).tendsto
  have hb := (ha.sub_const (‖(Bridge.filtration H).residual t (Carry.correction H x f)‖^2)).abs.sqrt
  simp only [sub_self,abs_zero,Real.sqrt_zero] at hb
  refine tendsto_iff_dist_tendsto_zero.mpr (hb.congr ?_)
  intro s
  rw [dist_eq_norm,forecast,forecast]
  rcases le_total s t with h|h
  · rw [← Bridge.step_energy _ h,norm_sub_rev,abs_of_nonneg (sq_nonneg _),
      Real.sqrt_sq (norm_nonneg _)]
  rw [abs_sub_comm,← Bridge.step_energy _ h,abs_of_nonneg (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _)]

end RegularCapacity.ScalarRow
end
