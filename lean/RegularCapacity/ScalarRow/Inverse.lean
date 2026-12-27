import RegularCapacity.ScalarRow.Weight

/-!
# Inverse time and the remaining mass to the right of a stopping level
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.ScalarRow

open MeasureTheory Filter Topology Set
open ScalarClock
variable {p : ℝ → ℝ} {r t : ℝ}

theorem reference_le (h : Schedule p) (ht : t ∈ Icc (0:ℝ) 1) :
    q p t ≤ t := mul_le_of_le_one_right ht.1 (h.range ht).2

theorem reference_mem (h : Schedule p) (ht : t ∈ Icc (0:ℝ) 1) :
    q p t ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg ht.1 (h.range ht).1,(reference_le h ht).trans ht.2⟩

theorem level (h : Schedule p) (r : ℝ) :
    ∃ t ∈ Icc (0:ℝ) 1, q p t = clamp r := by
  apply intermediate_value_Icc zero_le_one h.reference.cont
  simpa only [q,zero_mul,h.finish,one_mul] using clamp_mem r

structure Inverse (p : ℝ → ℝ) : Prop extends Schedule p where
  strict : StrictMonoOn (q p) (Icc 0 1)

namespace Inverse
variable (h : Inverse p)

def time (h : Inverse p) (r : ℝ) := (level h.toSchedule r).choose

theorem range_time (r : ℝ) : h.time r ∈ Icc (0:ℝ) 1 :=
  (level h.toSchedule r).choose_spec.1

theorem right (r : ℝ) : q p (h.time r) = clamp r :=
  (level h.toSchedule r).choose_spec.2

theorem left (ht : t ∈ Icc (0:ℝ) 1) : h.time (q p t) = t :=
  h.strict.injOn (h.range_time _) ht ((h.right _).trans (clamp_eq (reference_mem h.toSchedule ht)))

theorem monotone : Monotone h.time := by
  intro a b hab
  apply (h.strict.le_iff_le (h.range_time _) (h.range_time _)).mp
  rw [h.right,h.right]
  exact max_le_max le_rfl (min_le_min le_rfl hab)

def weight (h : Inverse p) : Weight where
  val r := p (h.time r)
  measurable := Monotone.measurable fun a b hab =>
    h.mono (h.range_time a) (h.range_time b) (h.monotone hab)
  bounds r := h.range (h.range_time r)

theorem recover (ht : t ∈ Icc (0:ℝ) 1) : h.weight.val (q p t) = p t := by
  simp only [weight,h.left ht]

theorem mass (hr : r ∈ Icc (0:ℝ) 1) :
    (∫ t, velocity p t * (through (h.clock.q t)).val r ∂timeMeasure) =
      1 - h.weight.val r := by
  have hu := h.range_time r
  rw [show h.weight.val r = p (h.time r) from rfl,
    show 1 - p (h.time r) = p 1 - p (h.time r) by rw [h.finish],
    h.diff hu.1 hu.2 le_rfl]
  rw [← Measure.restrict_restrict_of_subset (Ioc_subset_Ioc hu.1 (le_refl (1:ℝ))),
    setIntegral_congr_set (Ioc_ae_eq_Icc (a := h.time r) (b := (1:ℝ))),
    ← integral_indicator (f := velocity p) measurableSet_Icc]
  refine integral_congr_ae ?_
  filter_upwards [domain] with t ht
  have hv : r ≤ q p t ↔ h.time r ≤ t := by
    have he := h.strict.le_iff_le hu ht
    rw [h.right,clamp_eq hr] at he
    exact he
  simp [through,h.q_eq,clamp_eq ht,hv,ht.2,Set.indicator,mul_ite]

end Inverse

end RegularCapacity.ScalarRow
end

/-!
# Exchange in duality on the predictable measure
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.ScalarRow

open MeasureTheory Filter Topology Set
open ScalarClock
variable {p : ℝ → ℝ} {r t : ℝ}

theorem Inverse.exchange (h : Inverse p) {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}
    [SFinite ν] {u b : Z → ℝ} (hu : Measurable u)
    (ha : ∀ᵐ z ∂ν, u z ∈ Icc (0:ℝ) 1) (hb : Integrable b ν) :
    (∫ t, velocity p t * (∫ z, (through (q p t)).val (u z) * b z ∂ν) ∂timeMeasure) =
      ∫ z, (1 - h.weight.val (u z)) * b z ∂ν := by
  let F := fun t z => velocity p t * ((through (h.clock.q t)).val (u z) * b z)
  have hi : Integrable (Function.uncurry F) (timeMeasure.prod ν) := by
    have hm : MeasurableSet {y : ℝ × Z | u y.2 ≤ h.clock.q y.1} :=
      measurableSet_le (hu.comp measurable_snd) (h.change.monotone.measurable.comp measurable_fst)
    refine ((h.integrable.mul_prod hb).indicator hm).congr (Eventually.of_forall ?_)
    intro y
    by_cases he : u y.2 ≤ h.clock.q y.1 <;>
      simp [Function.uncurry,F,through,Set.indicator,he]
  refine Eq.trans ?_ ((integral_integral_swap hi).trans (integral_congr_ae ?_))
  · refine integral_congr_ae ?_
    filter_upwards [domain] with t ht
    simp only [F,h.q_eq,clamp_eq ht,integral_const_mul]
  filter_upwards [ha] with z hz
  rw [← h.mass hz,← integral_mul_const]
  exact integral_congr_ae (Eventually.of_forall fun t => (mul_assoc _ _ _).symm)

end RegularCapacity.ScalarRow
end

/-!
# Weighted forecasts tested against any square integrable random variable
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

theorem pairing (h : Inverse p) (g f : Integrand H) :
    (∫ t, velocity p t * ⟪g,multiply H (through (q p t)) f⟫_ℝ ∂timeMeasure) =
      ⟪g,f - multiply H h.weight f⟫_ℝ := by
  let : MeasurableSpace (NNReal × Ω) := (Stochastic.past H).predictable
  have ha : ∀ᵐ z ∂Stochastic.ν H, (z.1:ℝ) ∈ Icc (0:ℝ) 1 := by
    filter_upwards [ae_fst_mem_Ioc_trimMeasureT (μ := μ) 1 (Stochastic.past H)] with z hz
    exact ⟨by positivity,by exact_mod_cast hz.2⟩
  have hi : Integrable (fun z => g z * f z) (Stochastic.ν H) :=
    (Lp.memLp g).integrable_mul (Lp.memLp f)
  refine Eq.trans ?_ ((h.exchange (time_measurable H) ha hi).trans ?_)
  · refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [Response.pairing (D := g) .rfl (multiply_ae H (through (q p t)) f)]
    exact congrArg _ (integral_congr_ae (Eventually.of_forall fun z => mul_left_comm _ _ _))
  rw [Response.pairing (D := g) .rfl (Lp.coeFn_sub f (multiply H h.weight f))]
  refine integral_congr_ae ?_
  filter_upwards [multiply_ae H h.weight f] with z hz
  rw [Pi.sub_apply,hz]
  ring

theorem test (h : Inverse p) (h₀ : p 0 = 0)
    (D : Lp ℝ 2 μ) (x : ℝ) (f : Integrand H) :
    (∫ t, velocity p t * ⟪D,forecast H x f (q p t)⟫_ℝ ∂timeMeasure) =
      ⟪D,Carry.correction H x f - ito H (multiply H h.weight f)⟫_ℝ := by
  let g := (ContinuousLinearMap.adjoint (ito H)) D
  let A := fun t => ⟪g,multiply H (through (q p t)) f⟫_ℝ
  let c := ⟪D,Lp.const 2 μ x⟫_ℝ
  have hg : ∀ v : Integrand H, ⟪g,v⟫_ℝ = ⟪D,ito H v⟫_ℝ :=
    fun v => ContinuousLinearMap.adjoint_inner_left (ito H) v D
  have he : ∀ t ∈ Icc (0:ℝ) 1, ⟪D,forecast H x f (q p t)⟫_ℝ = c + A t := by
    intro t ht
    rw [forecast_eq H (reference_mem h.toSchedule ht),Carry.correction,inner_add_right]
    exact congrArg _ (hg _).symm
  have ha : Integrable (fun t => velocity p t * A t) timeMeasure := by
    have hc := (forecast_cont H x f).comp h.reference.cont
      (fun _ => reference_mem h.toSchedule)
    have hv : ContinuousOn A (Icc 0 1) := by
      refine (((continuousOn_const (c := D)).inner hc).sub (continuousOn_const (c := c))).congr ?_
      intro t ht
      simp only [Pi.sub_apply,Function.comp_apply,he t ht,add_sub_cancel_left]
    have hi : IntegrableOn (velocity p) (Icc 0 1) volume := by
      rw [IntegrableOn,← Measure.restrict_congr_set Ioc_ae_eq_Icc]
      exact h.integrable
    exact (hi.mul_continuousOn hv isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hz : (∫ t, velocity p t ∂timeMeasure) = 1 := by
    simpa only [h.finish,h₀,sub_zero] using (h.diff le_rfl zero_le_one le_rfl).symm
  rw [integral_congr_ae (domain.mono fun t ht => congrArg (velocity p t * ·) (he t ht))]
  simp only [mul_add]
  rw [integral_add (h.integrable.mul_const c) ha,integral_mul_const,hz,one_mul,
    show (∫ t, velocity p t * A t ∂timeMeasure) = _ from pairing H h g f,
    hg,map_sub,Carry.correction,add_sub_assoc,inner_add_right]

end RegularCapacity.ScalarRow
end
