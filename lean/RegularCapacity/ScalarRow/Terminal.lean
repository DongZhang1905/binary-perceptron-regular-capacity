import RegularCapacity.ScalarRow.Inverse

/-!
# Recovering the full correction from drift and volatility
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

theorem drift_integrable (h : Schedule p) (x : ℝ) (f : Integrand H) :
    Integrable (fun t => velocity p t • forecast H x f (q p t)) timeMeasure := by
  have hc := (forecast_cont H x f).comp h.reference.cont
    (fun _ => reference_mem h)
  have hi : IntegrableOn (velocity p) (Icc 0 1) volume := by
    rw [IntegrableOn,← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact h.integrable
  exact (hi.smul_continuousOn hc isCompact_Icc).mono_set Ioc_subset_Icc_self

theorem terminal (h : Inverse p) (h₀ : p 0 = 0) (x : ℝ) (f : Integrand H) :
    (∫ t, velocity p t • forecast H x f (q p t) ∂timeMeasure) +
      ito H (multiply H h.weight f) = Carry.correction H x f := by
  apply eq_sub_iff_add_eq.mp
  apply ext_inner_left ℝ
  intro D
  rw [← integral_inner (drift_integrable H h.toSchedule x f)]
  simpa only [real_inner_smul_right] using test H h h₀ D x f

end RegularCapacity.ScalarRow
end

/-!
# Scalar rows in Brownian time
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
variable {b : ℝ → Lp ℝ 2 μ} {a : ℝ} {u : ℝ → ℝ}

/-- Only the drift integral runs in column time. The stochastic correction
is indexed by the Brownian time r = q(t). -/
def offset (p : ℝ → ℝ) (b : ℝ → Lp ℝ 2 μ) (g : Integrand H) :=
  (∫ t, √(velocity p t) • b t ∂timeMeasure) + ito H g

def charge (p : ℝ → ℝ) (b : ℝ → Lp ℝ 2 μ) (g : Integrand H) (t : ℝ) :=
  ‖b t‖ ^ 2 + velocity (q p) t / p t * Carry.density H g (q p t)

structure Control (p : ℝ → ℝ) (b : ℝ → Lp ℝ 2 μ) (g : Integrand H) : Prop where
  clock : Inverse p
  measurable : AEStronglyMeasurable b timeMeasure
  adapted : ∀ᵐ t ∂timeMeasure, b t ∈ (Bridge.filtration H).space (q p t)
  integrable : Integrable (fun t => √(velocity p t) • b t) timeMeasure
  nonneg : ∀ᵐ z ∂Stochastic.ν H, 0 ≤ 1 + g z

def drift (p : ℝ → ℝ) (x : ℝ) (f : Integrand H) (t : ℝ) :=
  √(velocity p t) • forecast H x f (q p t)

theorem twice (p : ℝ → ℝ) (x : ℝ) (f : Integrand H) :
    (fun t => √(velocity p t) • drift H p x f t) =
    (fun t => velocity p t • forecast H x f (q p t)) := by
  ext1 t
  rw [drift,smul_smul,Real.mul_self_sqrt (velocity_nonneg _ _)]

theorem control (h : Inverse p) (x : ℝ)
    (hf : ∀ᵐ z ∂Stochastic.ν H, f z ∈ Icc (-1:ℝ) 0) :
    Control H p (drift H p x f) (multiply H h.weight f) := by
  refine ⟨h,?_,?_,?_,(contraction H h.weight hf).mono fun _ he => he.1⟩
  · have hc := (forecast_cont H x f).comp h.reference.cont
      (fun _ => reference_mem h.toSchedule)
    exact (measurable_velocity p).sqrt.aestronglyMeasurable.smul
      ((hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
  · exact Eventually.of_forall fun t => Submodule.smul_mem _ _ (Bridge.predict_mem _ _ _)
  rw [twice]
  exact drift_integrable H h.toSchedule x f

end RegularCapacity.ScalarRow
end

/-!
# Exact recovery at every optimum of the variational problem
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
variable {b : ℝ → Lp ℝ 2 μ} {a : ℝ} {u : ℝ → ℝ}

theorem price (h : Calibration H P x f p Q) :
    let i : Inverse p := ⟨h.schedule,h.increasing⟩
    ∀ᵐ t ∂timeMeasure,
      Canonical.value * charge H p (drift H p x f) (multiply H i.weight f) t = P.h t ^ 2 := by
  intro i
  filter_upwards [h.energy,domain,
    h.schedule.ae_pull h.positive (density H i.weight f)] with t he ht hd
  rw [charge,drift,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    mul_pow,Real.sq_sqrt (velocity_nonneg _ _),hd,i.recover ht]
  exact he

theorem realize (ha : Carry.Feasible H Canonical.value P x f) :
    ∃ (p : ℝ → ℝ) (Q : ℝ) (b : ℝ → Lp ℝ 2 μ) (g : Integrand H),
      Calibration H P x f p Q ∧ Control H p b g ∧
      (∀ᵐ z ∂Stochastic.ν H, 1 + g z ≤ 1) ∧
      (∀ᵐ t ∂timeMeasure, Canonical.value * charge H p b g t = P.h t ^ 2) ∧
      offset H p b g = Carry.correction H x f ∧
      (∀ᵐ ω ∂μ, 0 ≤ (Positive.endpoint H + offset H p b g) ω) := by
  obtain ⟨p,Q,h⟩ := calibrate H ha
  let i : Inverse p := ⟨h.schedule,h.increasing⟩
  have hf := Stochastic.bounded H (Carry.optimum_of_feasible H ha) (Carry.represented H x f)
  have he : offset H p (drift H p x f) (multiply H i.weight f) = Carry.correction H x f := by
    rw [offset,twice]
    exact terminal H i h.initial x f
  refine ⟨p,Q,drift H p x f,multiply H i.weight f,h,control H i x hf,
    (contraction H i.weight hf).mono fun _ hz => hz.2,price H h,he,?_⟩
  rw [he]
  filter_upwards [(Carry.terminal_identity H x f).mpr ha.terminal,
    Lp.coeFn_add (Positive.endpoint H) (Carry.correction H x f)] with ω hw hz
  rw [hz]
  exact hw

end RegularCapacity.ScalarRow
end
