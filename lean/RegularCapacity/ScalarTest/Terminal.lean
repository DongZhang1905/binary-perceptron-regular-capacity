import RegularCapacity.ScalarTest.Fiber

/-!
# Representability of the terminal row and its innovations
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.ScalarTest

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
open ScalarRow (reference_mem offset)

structure Adapted (p : ℝ → ℝ) (b : ℝ → Lp ℝ 2 μ) : Prop where
  clock : Schedule p
  history : ∀ᵐ t ∂timeMeasure, b t ∈ (Bridge.filtration H).space (q p t)
  integrable : Integrable (fun t => √(velocity p t) • b t) timeMeasure

variable {H}

omit [IsProbabilityMeasure μ] in
theorem adapted (h : ScalarRow.Control H p b g) : Adapted H p b :=
  ⟨h.clock.toSchedule,h.adapted,h.integrable⟩

theorem Adapted.known (h : Adapted H p b) (g : Integrand H) :
    offset H p b g ∈ (Bridge.filtration H).space 1 := by
  apply Submodule.add_mem
  · rw [← Submodule.starProjection_eq_self_iff,
      ← ((Bridge.filtration H).space 1).starProjection.integral_comp_comm h.integrable]
    refine integral_congr_ae ?_
    filter_upwards [h.history,domain] with t ht hu
    exact Submodule.starProjection_eq_self_iff.mpr (Submodule.smul_mem _ _
      ((Bridge.filtration H).increasing (reference_mem h.clock hu).2 ht))
  have he := (Stochastic.predict_eq H 1 (ito H g)).trans (Stochastic.process H le_rfl g)
  rw [NNReal.coe_one,show integralAt H 1 g = ito H g from
    MathFin.ItoIntegralProcessGeneral.itoProcessCLM_terminal_eq (Stochastic.motionPath H) 1
      H.measurable_mk g] at he
  exact Submodule.starProjection_eq_self_iff.mp (Lp.ext he)

theorem test_of_mem {D : Lp ℝ 2 μ} (hd : D ∈ (Bridge.filtration H).space 1) :
    ∃ x f, D = Carry.correction H x f := by
  have he : (Bridge.filtration H).predict 1 D = D :=
    Submodule.starProjection_eq_self_iff.mpr hd
  have ha := Stochastic.predict_eq H 1 D
  rw [NNReal.coe_one,he] at ha
  obtain ⟨f,hf,_⟩ := MathFin.exists_itoIntegral_representation (Stochastic.motionPath H)
    H.measurable_mk H.continuous_mk 1 D
    (stronglyMeasurable_condExp.aestronglyMeasurable.congr ha.symm)
  exact ⟨_,f,Stochastic.eq_sum H hf⟩

theorem Adapted.innovation (h : Adapted H p b) (g : Integrand H) (hs : s ≤ 1) :
    ∃ x f, (Bridge.filtration H).residual s (offset H p b g) = Carry.correction H x f :=
  test_of_mem (Submodule.sub_mem _ (h.known g)
    ((Bridge.filtration H).increasing hs (Bridge.predict_mem _ _ _)))

end RegularCapacity.ScalarTest
end

/-!
# Identification of the scalar cost, including stopped intervals
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.ScalarTest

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
open ScalarRow (reference_mem offset)

def drift (p : ℝ → ℝ) (b : ℝ → Lp ℝ 2 μ) (t : ℝ) := √(velocity p t) • b t

def change (h : Schedule p) (g : Integrand H) (t : ℝ) :=
  -(√(h.clock.Q t) • z H h g t)

theorem price_bound (h : Schedule p) (b : ℝ → Lp ℝ 2 μ) (g : Integrand H) :
    Projection.price h.clock (drift p b) (change H h g) ≤ᵐ[timeMeasure]
      ScalarRow.charge H p b g := by
  filter_upwards [domain,h.transfer (fiber_energy H g)] with t ht he
  change ‖√(velocity p t) • b t‖^2 / velocity p t +
    ‖-(√(velocity (q p) t) • fiber H g (h.clock.q t))‖^2 / h.clock.p t ≤ _
  rw [norm_neg,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,mul_pow,
    Real.sq_sqrt (velocity_nonneg _ _),Real.sq_sqrt (velocity_nonneg _ _),
    h.p_eq,h.q_eq,clamp_eq ht,ScalarRow.charge]
  apply add_le_add
  · rcases (velocity_nonneg p t).eq_or_lt with hz|hz
    · simp [← hz]
    exact le_of_eq (by field_simp)
  rw [div_mul_eq_mul_div]
  rcases (velocity_nonneg (q p) t).eq_or_lt with hz|hz
  · simp [← hz]
  rw [he hz]

theorem price_meas (h : Schedule p) (hb : AEStronglyMeasurable b timeMeasure) (g : Integrand H) :
    AEStronglyMeasurable (Projection.price h.clock (drift p b) (change H h g)) timeMeasure := by
  have hv : Integrable (fun t => h.clock.Q t * ‖z H h g t‖^2) timeMeasure :=
    h.change.pullback (square H g).1
  have hd : AEStronglyMeasurable (drift p b) timeMeasure :=
    (measurable_velocity p).sqrt.aestronglyMeasurable.smul hb
  have he : (fun t => ‖change H h g t‖^2) = (fun t => h.clock.Q t * ‖z H h g t‖^2) := by
    funext t
    rw [change,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
      mul_pow,Real.sq_sqrt (h.clock.reference _)]
  unfold Projection.price
  simp_rw [show ∀ t, ‖change H h g t‖^2 = _ from congrFun he]
  exact (((hd.norm.aemeasurable.pow_const 2).div (measurable_velocity p).aemeasurable).add
    (hv.aemeasurable.div h.clock.measurable_p.aemeasurable)).aestronglyMeasurable

end RegularCapacity.ScalarTest
end

/-!
# From instantaneous scalar budgets to admissible dual data
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.ScalarTest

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
open ScalarRow (reference_mem offset)

variable {H}
theorem Adapted.data (h : Adapted H p b) (hb : AEStronglyMeasurable b timeMeasure)
    (ha : 0 < a) (hi : Integrable u timeMeasure)
    (hc : ∀ᵐ t ∂timeMeasure, a * ScalarRow.charge H p b g t ≤ u t) :
    Admissible h.clock.clock (drift p b) (change H h.clock g) ∧
    (∀ᵐ t ∂timeMeasure, a *
      Projection.price h.clock.clock (drift p b) (change H h.clock g) t ≤ u t) := by
  have hu := (price_bound H h.clock b g).mono (fun t ht => mul_le_mul_of_nonneg_left ht ha.le)
  have hm := (hu.and hc).mono fun _ ht => ht.1.trans ht.2
  refine ⟨⟨Eventually.of_forall ?_,?_,?_⟩,hm⟩
  · intro t ht
    change velocity p t = 0 at ht
    simp [drift,ht]
  · filter_upwards [h.clock.stops] with t ht
    intro he
    simp [change,ht he]
  refine (hi.div_const a).mono' (price_meas H h.clock hb g) ?_
  filter_upwards [hm] with t ht
  have hn : 0 ≤ Projection.price h.clock.clock (drift p b) (change H h.clock g) t :=
    add_nonneg (div_nonneg (sq_nonneg _) (h.clock.clock.physical _))
      (div_nonneg (sq_nonneg _) (h.clock.clock.nonneg _))
  rw [Real.norm_eq_abs,abs_of_nonneg hn,le_div_iff₀ ha,mul_comm]
  exact ht

omit [IsProbabilityMeasure μ] in
theorem Adapted.earlier (h : Adapted H p b) (D : Lp ℝ 2 μ) :
    ∀ᵐ t ∂timeMeasure, ⟪(Bridge.filtration H).predict (h.clock.clock.q t) D,drift p b t⟫_ℝ =
      ⟪D,drift p b t⟫_ℝ := by
  filter_upwards [h.history,domain] with t ht hu
  rw [h.clock.q_eq,clamp_eq hu]
  have hz := (Submodule.mem_orthogonal _ _).mp
    ((Bridge.filtration H).orthogonal (q p t) D) (drift p b t) (Submodule.smul_mem _ _ ht)
  rw [Past.residual,inner_sub_right,sub_eq_zero] at hz
  rw [real_inner_comm,← hz,real_inner_comm]

end RegularCapacity.ScalarTest
end
