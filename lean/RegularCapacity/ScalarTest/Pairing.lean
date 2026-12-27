import RegularCapacity.ScalarTest.Terminal

/-!
# Exact pairing of a row with a Brownian martingale test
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

theorem Adapted.pair (h : Adapted H p b) (x : ℝ) (f g : Integrand H) :
    let R := Projection.pairing h.clock.clock (M H h.clock x f) (z H h.clock f)
      (drift p b) (change H h.clock g)
    Integrable R timeMeasure ∧
    (∫ t, R t ∂timeMeasure) = ⟪Carry.correction H x f,offset H p b g⟫_ℝ := by
  intro R
  let D := Carry.correction H x f
  have hd : Integrable (drift p b) timeMeasure := h.integrable
  have hb := hd.const_inner (𝕜 := ℝ) D
  obtain ⟨hi,he⟩ := lifted H h.clock f g
  have hr : R =ᵐ[timeMeasure] fun t => ⟪D,drift p b t⟫_ℝ +
      h.clock.clock.Q t * ⟪z H h.clock f t,z H h.clock g t⟫_ℝ := by
    filter_upwards [h.earlier D] with t ht
    change ⟪(Bridge.filtration H).predict _ D,drift p b t⟫_ℝ -
      ⟪√(h.clock.clock.Q t) • z H h.clock f t,change H h.clock g t⟫_ℝ = _
    rw [ht,change,inner_neg_right,sub_neg_eq_add,real_inner_smul_left,real_inner_smul_right,
      ← mul_assoc,Real.mul_self_sqrt (h.clock.clock.reference _)]
  refine ⟨(hb.add hi).congr hr.symm,?_⟩
  rw [integral_congr_ae hr]
  erw [integral_add hb hi,he,integral_inner hd]
  rw [offset,inner_add_right,Stochastic.test_inner H (Carry.represented H x f)]
  rfl

theorem Adapted.test (h : Adapted H p b) (x : ℝ) (f g : Integrand H)
    (he : ⟪Carry.correction H x f,offset H p b g⟫_ℝ = ‖Carry.correction H x f‖^2) :
    let R := Projection.pairing h.clock.clock (M H h.clock x f) (z H h.clock f)
      (drift p b) (change H h.clock g)
    AEStronglyMeasurable R timeMeasure ∧
    (∫ t, R t ∂timeMeasure) = ‖Carry.correction H x f‖^2 :=
  ⟨(h.pair x f g).1.1,(h.pair x f g).2.trans he⟩

end RegularCapacity.ScalarTest
end

/-!
# Simultaneous total and residual norm bounds for scalar controls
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

theorem restrict_tail (hs : s ∈ Icc (0:ℝ) 1) (u : ℝ → ℝ) :
    (∫ t in {t | s < clamp t}, u t ∂timeMeasure) = ∫ t in Ioc s 1, u t := by
  have he : {t | s < clamp t} =ᵐ[timeMeasure] Ioc s 1 := by
    filter_upwards [domain] with t ht
    simp only [clamp_eq ht,mem_Ioc,ht.2,and_true]
  rw [setIntegral_congr_set he,timeMeasure,
    Measure.restrict_restrict_of_subset (Ioc_subset_Ioc hs.1 le_rfl)]

variable {H}

theorem Adapted.within (h : Adapted H p b) (hb : AEStronglyMeasurable b timeMeasure)
    (ha : 0 < a) (hi : Integrable u timeMeasure)
    (hc : ∀ᵐ t ∂timeMeasure, a * ScalarRow.charge H p b g t ≤ u t) :
    Within (Bridge.filtration H) a (∫ t, u t ∂timeMeasure)
      (fun r => ∫ t in Ioc r 1, u t) (offset H p b g) := by
  obtain ⟨had,hu⟩ := h.data hb ha hi hc
  constructor
  · obtain ⟨x,f,he⟩ := test_of_mem (h.known g)
    obtain ⟨hm,heq⟩ := h.test x f g (by rw [he,real_inner_self_eq_norm_sq])
    rw [he]
    have hd := (moments H h.clock x f).terminal_bound had hm heq
    refine (mul_le_mul_of_nonneg_left hd ha.le).trans ?_
    rw [← integral_const_mul]
    exact integral_mono_ae (had.integrable.const_mul _) hi hu
  intro r hr
  obtain ⟨x,f,he⟩ := h.innovation g hr.2
  obtain ⟨hm,heq⟩ := h.test x f g (by
    rw [← he,real_inner_comm,Past.residual_inner])
  have hz : ∀ t, h.clock.clock.q t ≤ r → M H h.clock x f t = 0 := by
    intro t ht
    rw [M,forecast,← he,Past.earlier _ ht]
  have hd := (moments H h.clock x f).tail_bound had hm heq hz
  dsimp only
  rw [he,← restrict_tail hr]
  refine (mul_le_mul_of_nonneg_left hd ha.le).trans ?_
  rw [← integral_const_mul]
  exact integral_mono_ae (had.integrable.integrableOn.const_mul _) hi.integrableOn
    (ae_restrict_of_ae hu)

end RegularCapacity.ScalarTest
end
