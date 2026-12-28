import RegularCapacity.Physical.Row

/-!
# Dual pairing for a filtered row in physical time
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Physical

open MeasureTheory Filter Topology Set
open ProbabilityTheory Predictable Columns
open MathFin.FilteredIto.CommonPredictable MathFin.FilteredIto.CommonIntegral
open MathFin.FilteredIto.CommonL2 MathFin.FilteredIto.CommonProcessGeneral
open MathFin.ItoIntegralL2 hiding timeMeasure
open scoped InnerProductSpace
open Innovation (J)
open ScalarClock (timeMeasure)
open Smoothing (normal)
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filtration NNReal mΩ} {W : NNReal → Ω → ℝ} {s t : NNReal}
  {a : ℝ} {f : Space μ F 1}
open Noise (head)
variable {V : NNReal → Ω → ℝ} {H : IsPreBrownianReal V μ} {B : IsFilteredPreBrownian W F μ}
  {C : Warp.Clock} {D : Lp ℝ 2 μ} {x y : ℝ} {u v : NNReal}
open Stochastic (Integrand ito)
open RegularCapacity.Positive (natural)
open scoped Classical
open Projection (Information)
open ScalarClock (q velocity Schedule forecast)
variable {g : Space μ F 1} {k : Integrand H} {p : ℝ → ℝ}
open Projection (Admissible deficit Within capacityAt)
open ScalarTest (drift)
open ScalarClock (velocity_nonneg)
variable {b : ℝ → Lp ℝ 2 μ} {w : ℝ → ℝ} {ε : ℝ}

theorem centered (B : IsFilteredPreBrownian W F μ) (g : Space μ F 1) (x : ℝ) :
    ⟪Lp.const 2 μ x,J B g⟫_ℝ = 0 := by
  have hh : (∫ ω, J B g ω ∂μ) = 0 :=
    (integral_condExp (F.le 0) (f := ⇑(J B g)) (μ := μ)).symm.trans
      ((integral_congr_ae (Innovation.centered B g)).trans (integral_zero _ _))
  rw [Response.pairing (Lp.coeFn_const 2 μ x) .rfl]
  simp only [Function.const_apply,integral_const_mul,hh,mul_zero]

theorem Aligned.test (h : Aligned B H C) (x : ℝ) (k : Integrand H) (g : Space μ F 1) :
    ⟪Carry.correction H x k,J B g⟫_ℝ = ⟪transport B H k,g⟫_ℝ := by
  rw [Carry.correction,inner_add_left,centered,zero_add,← h.integral,Innovation.scalar]

namespace Row
variable (h : Row p b g) (hm : Aligned B H (Warp.Clock.schedule h.clock))
include h hm

theorem pair (x : ℝ) (k : Integrand H) :
    let R := Projection.pairing h.clock.clock (ScalarTest.M H h.clock x k)
      (ScalarTest.z H h.clock k) (drift p b) (deviation g)
    Integrable R timeMeasure ∧ (∫ t, R t ∂timeMeasure) =
      ⟪Carry.correction H x k,shift B p b g⟫_ℝ := by
  intro R
  let T := Carry.correction H x k
  let C := Warp.Clock.schedule h.clock
  have hi := h.integrable.const_inner (𝕜 := ℝ) T
  obtain ⟨hv,he⟩ := bracket (transport B H k) g
  have hr : R =ᵐ[timeMeasure] fun t => ⟪T,drift p b t⟫_ℝ +
      ⟪sliceAt (transport B H k) t,sliceAt g t⟫_ℝ := by
    filter_upwards [h.past,hm.sliceAt_eq k,ScalarClock.domain] with t ht hu ha
    have hh : AEStronglyMeasurable[F t.toNNReal] (⇑(drift p b t)) μ :=
      ((ht.const_smul (√(velocity p t))).congr (Lp.coeFn_smul _ _).symm)
    change ⟪forecast H x k (C.time t),drift p b t⟫_ℝ -
      ⟪√(C.d t) • ScalarTest.fiber H k (C.time t),-sliceAt g t⟫_ℝ = _
    rw [hm.history_pair k x ha hh,inner_neg_right,sub_neg_eq_add,hu]
  refine ⟨(hi.add hv).congr hr.symm,?_⟩
  rw [integral_congr_ae hr]
  erw [integral_add hi hv,he,integral_inner h.integrable]
  rw [shift,inner_add_right,hm.test]
end Row

end RegularCapacity.Physical
end

/-!
# Terminal projection preserves both budget inequalities and decreases the deficit
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Physical

open MeasureTheory Filter Topology Set
open ProbabilityTheory Predictable Columns
open MathFin.FilteredIto.CommonPredictable MathFin.FilteredIto.CommonIntegral
open MathFin.FilteredIto.CommonL2 MathFin.FilteredIto.CommonProcessGeneral
open MathFin.ItoIntegralL2 hiding timeMeasure
open scoped InnerProductSpace
open Innovation (J)
open ScalarClock (timeMeasure)
open Smoothing (normal)
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filtration NNReal mΩ} {W : NNReal → Ω → ℝ} {s t : NNReal}
  {a : ℝ} {f : Space μ F 1}
open Noise (head)
variable {V : NNReal → Ω → ℝ} {H : IsPreBrownianReal V μ} {B : IsFilteredPreBrownian W F μ}
  {C : Warp.Clock} {D : Lp ℝ 2 μ} {x y : ℝ} {u v : NNReal}
open Stochastic (Integrand ito)
open RegularCapacity.Positive (natural)
open scoped Classical
open Projection (Information)
open ScalarClock (q velocity Schedule forecast)
variable {g : Space μ F 1} {k : Integrand H} {p : ℝ → ℝ}
open Projection (Admissible deficit Within capacityAt)
open ScalarTest (drift)
open ScalarClock (velocity_nonneg)
variable {b : ℝ → Lp ℝ 2 μ} {w : ℝ → ℝ} {ε : ℝ}

open Projection (Past)
open Endpoint (negative negative_integrable)

omit [IsProbabilityMeasure μ] in
theorem tested (G : Information Ω) {X : Lp ℝ 2 μ} (hx : X ∈ (G.past μ).space 1)
    (Y : Lp ℝ 2 μ) :
    ⟪X,Y⟫_ℝ = ⟪X,(G.past μ).predict 1 Y⟫_ℝ := by
  have he := (Submodule.mem_orthogonal _ _).mp ((G.past μ).orthogonal 1 Y) X hx
  rwa [Past.residual,inner_sub_right,sub_eq_zero] at he

theorem project (G : Information Ω) (Y : Lp ℝ 2 μ) :
    deficit ((G.past μ).predict 1 Y) ≤ deficit Y := by
  let f := fun ω => negative (Y ω)
  have hi := (Lp.memLp Y).integrable one_le_two
  have hf : Integrable f μ := negative_integrable hi
  have h₁ := condExp_mono (m := G.sigma 1) (integrable_const (0:ℝ)) hf
    (Eventually.of_forall fun _ => le_max_left _ _)
  have h₂ := condExp_mono (m := G.sigma 1) hi.neg hf
    (Eventually.of_forall fun _ => le_max_right _ _)
  rw [condExp_const (G.le 1)] at h₁
  have he := condExp_neg (m := G.sigma 1) (μ := μ) (f := ⇑Y)
  rw [deficit,deficit,← integral_condExp (G.le 1) (f := f)]
  refine integral_mono_ae (negative_integrable ((Lp.memLp _).integrable one_le_two))
    integrable_condExp ?_
  filter_upwards [G.prediction 1 Y,h₁,h₂,he] with ω hw h₁ h₂ hn
  exact max_le h₁ (by rw [hw];exact (show _ = _ from hn.symm).trans_le h₂)

theorem reduce (H : IsPreBrownianReal V μ) (Y : Lp ℝ 2 μ) :
    deficit (RegularCapacity.Positive.endpoint H + (Bridge.filtration H).predict 1 Y) ≤
      deficit (RegularCapacity.Positive.endpoint H + Y) := by
  have he := project (natural H) (RegularCapacity.Positive.endpoint H + Y)
  have hs : RegularCapacity.Positive.endpoint H ∈ (Bridge.filtration H).space 1 := by
    rw [← Noise.last H]
    exact Noise.known H ⟨zero_le_one,le_rfl⟩ (Noise.head_early _)
  unfold Bridge.filtration at hs
  rw [Past.predict,map_add,Submodule.starProjection_eq_self_iff.mpr hs] at he
  exact he

namespace Row

variable (h : Row p b g) (hm : Aligned B H (Warp.Clock.schedule h.clock))
include h hm

theorem evaluated (x : ℝ) (k : Integrand H)
    (hx : Carry.correction H x k ∈ (Bridge.filtration H).space 1)
    (he : ⟪Carry.correction H x k,(Bridge.filtration H).predict 1 (shift B p b g)⟫_ℝ =
      ‖Carry.correction H x k‖^2) :
    let R := Projection.pairing h.clock.clock (ScalarTest.M H h.clock x k)
      (ScalarTest.z H h.clock k) (drift p b) (deviation g)
    AEStronglyMeasurable R timeMeasure ∧ (∫ t, R t ∂timeMeasure) =
      ‖Carry.correction H x k‖^2 :=
  ⟨(h.pair hm x k).1.1,(h.pair hm x k).2.trans
    ((tested (natural H) hx _).trans he)⟩

theorem within (ha : 0 < a) (hi : Integrable w timeMeasure)
    (hc : ∀ᵐ t ∂timeMeasure, a * cost p b g t ≤ w t) :
    Within (Bridge.filtration H) a (∫ t, w t ∂timeMeasure)
      (fun r => ∫ t in Ioc r 1, w t)
      ((Bridge.filtration H).predict 1 (shift B p b g)) := by
  obtain ⟨had,hu⟩ := h.data ha hi hc
  let D := (Bridge.filtration H).predict 1 (shift B p b g)
  have hd : D ∈ (Bridge.filtration H).space 1 := Bridge.predict_mem _ _ _
  constructor
  · obtain ⟨x,k,he⟩ := ScalarTest.test_of_mem hd
    obtain ⟨hv,heq⟩ := h.evaluated hm x k (he ▸ hd) (by
      change ⟪_,D⟫_ℝ = _
      rw [he,real_inner_self_eq_norm_sq])
    change a * ‖D‖^2 ≤ _
    rw [he]
    have hb := (ScalarTest.moments H h.clock x k).terminal_bound had hv heq
    refine (mul_le_mul_of_nonneg_left hb ha.le).trans ?_
    rw [← integral_const_mul]
    exact integral_mono_ae (had.integrable.const_mul _) hi hu
  intro r hr
  have hr' : (Bridge.filtration H).residual r D ∈ (Bridge.filtration H).space 1 :=
    Submodule.sub_mem _ hd ((Bridge.filtration H).increasing hr.2 (Bridge.predict_mem _ _ _))
  obtain ⟨x,k,he⟩ := ScalarTest.test_of_mem hr'
  obtain ⟨hv,heq⟩ := h.evaluated hm x k (he ▸ hr') (by
    rw [← he,real_inner_comm]
    exact Past.residual_inner _ _ _)
  have hz : ∀ t, h.clock.clock.q t ≤ r → ScalarTest.M H h.clock x k t = 0 := by
    intro t ht
    rw [ScalarTest.M,forecast,← he,Past.earlier _ ht]
  have hb := (ScalarTest.moments H h.clock x k).tail_bound had hv heq hz
  change a * ‖(Bridge.filtration H).residual r D‖^2 ≤ ∫ t in Ioc r 1, w t
  rw [he,← ScalarTest.restrict_tail hr]
  refine (mul_le_mul_of_nonneg_left hb ha.le).trans ?_
  rw [← integral_const_mul]
  exact integral_mono_ae (had.integrable.integrableOn.const_mul _) hi.integrableOn
    (ae_restrict_of_ae hu)
end Row

end RegularCapacity.Physical
end
