import RegularCapacity.Value.Factor

/-!
# Deterministic stochastic integrals are unchanged by extra adapted information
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
  {a b : ℝ} {f : Space μ F 1}
open Noise (head)
variable {V : NNReal → Ω → ℝ} {H : IsPreBrownianReal V μ} {B : IsFilteredPreBrownian W F μ}
  {C : Warp.Clock} {D : Lp ℝ 2 μ} {x y : ℝ} {u v : NNReal}

theorem time_measurable (F : Filtration NNReal mΩ) :
    Measurable[F.predictable] (fun z : NNReal × Ω => (z.1:ℝ)) := by
  let : MeasurableSpace (NNReal × Ω) := F.predictable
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
      (𝓕 := F) MeasurableSet.univ).union
        (measurableSet_predictable_Ioc_prod 0 r MeasurableSet.univ)
  exact NNReal.continuous_coe.measurable.comp hh

theorem axis (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration NNReal mΩ) : @MeasurePreserving (NNReal × Ω) ℝ F.predictable _ (fun z : NNReal × Ω => (z.1:ℝ))
    (domain μ F 1) timeMeasure := by
  have hf := measurePreserving_fst (μ := timeMeasureT 1) (ν := μ)
  have hp : MeasurePreserving ((↑) : NNReal → ℝ) (timeMeasureT 1) timeMeasure :=
    ⟨NNReal.continuous_coe.measurable,Carry.time_law⟩
  have he (A : Set ℝ) (ha : MeasurableSet A) := (hp.comp hf).measure_preimage ha.nullMeasurableSet
  let : MeasurableSpace (NNReal × Ω) := F.predictable
  refine ⟨time_measurable F,?_⟩
  ext S hS
  rw [Measure.map_apply (time_measurable F) hS]
  erw [trim_measurableSet_eq F.predictable_le_prod
      (time_measurable F hS)]
  exact he S hS

def deterministic (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration NNReal mΩ) : Noise.Space →ₗᵢ[ℝ] Space μ F 1 := by
  let : MeasurableSpace (NNReal × Ω) := F.predictable
  exact Projection.observation (axis μ F)

theorem deterministic_ae (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration NNReal mΩ) (u : Noise.Space) :
    ⇑(deterministic μ F u) =ᵐ[domain μ F 1] fun z => u z.1 := by
  let : MeasurableSpace (NNReal × Ω) := F.predictable
  exact Lp.coeFn_compMeasurePreserving u (axis μ F)

theorem indicator (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration NNReal mΩ) {t : NNReal} (ht : t ≤ 1) :
    deterministic μ F (head t) = Predictable.block (F := F)
      μ (show 0 ≤ t by positivity) ht MeasurableSet.univ := by
  apply Lp.ext
  let : MeasurableSpace (NNReal × Ω) := F.predictable
  filter_upwards [deterministic_ae μ F (head t),(axis μ F).quasiMeasurePreserving.ae (Noise.head_ae t),
    ae_fst_mem_Ioc_trimMeasureT (μ := μ) 1 F,
    Predictable.block_eq (F := F) (μ := μ) (show 0 ≤ t by positivity) ht
      MeasurableSet.univ] with z hz hh hu hb
  rw [hz,hb,hh]
  by_cases he : z.1 ≤ t <;> simp [Set.indicator,hu.1,he]


theorem observe (B : IsFilteredPreBrownian W F μ) (ht : t ≤ 1) :
    ⇑(J B (deterministic μ F (head t))) =ᵐ[μ] W t := by
  rw [indicator μ F ht]
  refine (Innovation.step B _ _ _).trans ?_
  filter_upwards [B.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hω
  simp [hω]

theorem integrate (B : IsFilteredPreBrownian W F μ) (u : Noise.Space) :
    J B (deterministic μ F u) = Noise.integrate B.toIsPreBrownianReal u := by
  let L := (J B).comp (deterministic μ F).toContinuousLinearMap -
    (Noise.integrate B.toIsPreBrownianReal).toContinuousLinearMap
  have hz : L.ker = ⊤ := by
    refine Noise.dense _ L.isClosed_ker ?_
    intro t ht
    let s : NNReal := ⟨t,ht.1⟩
    have hs : s ≤ 1 := ht.2
    change J B (deterministic μ F (head t)) - Noise.integrate B.toIsPreBrownianReal (head t) = 0
    exact sub_eq_zero.mpr (Lp.ext ((observe B hs).trans
      (Noise.observed B.toIsPreBrownianReal hs).symm))
  exact sub_eq_zero.mp (show u ∈ L.ker by rw [hz];exact Submodule.mem_top)

end RegularCapacity.Physical
end

/-!
# Construction in either order and the direction of time information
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
  {a b : ℝ} {f : Space μ F 1}
open Noise (head)
variable {V : NNReal → Ω → ℝ} {H : IsPreBrownianReal V μ} {B : IsFilteredPreBrownian W F μ}
  {C : Warp.Clock} {D : Lp ℝ 2 μ} {x y : ℝ} {u v : NNReal}
open Stochastic (Integrand ito)
open RegularCapacity.Positive (natural)
open scoped Classical

/-- Orthogonal time change on the deterministic integrals. The clock
may have flat intervals in the direction from physical to variance time. -/
def Aligned (B : IsFilteredPreBrownian W F μ) (H : IsPreBrownianReal V μ)
    (C : Warp.Clock) : Prop :=
  ∀ u, Noise.integrate H u = Noise.integrate B.toIsPreBrownianReal (C.embed u)

theorem forward (B : IsFilteredPreBrownian W F μ) (C : Warp.Clock) :
    Aligned B (Warp.motion B.toIsPreBrownianReal C) C :=
  Noise.transform B.toIsPreBrownianReal C.embed

theorem backward (H : IsPreBrownianReal V μ) (hd : ∀ᵐ t ∂timeMeasure, 0 < C.d t) :
    ∃ (W : NNReal → Ω → ℝ) (F : Filtration NNReal mΩ)
      (B : IsFilteredPreBrownian W F μ), F = natFiltration B.measurable_eval ∧ Aligned B H C := by
  let E := LinearIsometryEquiv.ofSurjective C.embed (C.onto_embed hd)
  let K := E.symm.toLinearIsometry
  have h := Noise.valid H K
  refine ⟨_,_,h.isFilteredPreBrownian (Noise.driver_meas H K),rfl,fun u => ?_⟩
  change Noise.integrate H u = Noise.integrate (Noise.valid H K) (C.embed u)
  rw [Noise.transform]
  exact congrArg (Noise.integrate H) (E.symm_apply_apply u).symm

namespace Aligned
variable (h : Aligned B H C)
include h

theorem seen (ht : t ≤ 1) (hu : (u:ℝ) ≤ C.time t) :
    Noise.coord H u ∈ (Bridge.filtration B.toIsPreBrownianReal).space t := by
  have hr : (u:ℝ) ∈ Icc (0:ℝ) 1 := ⟨u.coe_nonneg,hu.trans (C.range _).2⟩
  have he := (h (head u)).symm.trans (Noise.initial H hr)
  rw [Real.toNNReal_coe] at he
  rw [← he]
  apply Noise.known _ ⟨t.coe_nonneg,ht⟩
  apply C.embed_initial
  filter_upwards [Noise.head_early u] with x hx
  exact fun hv => hx (hu.trans_lt hv)

theorem history (ht : t ≤ 1) :
    (natural H).sigma (C.time t) ≤ eventuallyMeasurableSpace (F t) (ae μ) := by
  have hh := Noise.history_le H B.toIsPreBrownianReal (fun _ hu => h.seen ht hu)
  have hu : (natural B.toIsPreBrownianReal).sigma t ≤ eventuallyMeasurableSpace (F t) (ae μ) := by
    apply iSup_le
    intro i
    apply iSup_le
    intro hi
    have hm : Measurable[F t] (W i) :=
      (B.stronglyAdapted i).measurable.mono (F.mono (NNReal.coe_le_coe.mp hi)) le_rfl
    exact (show Measurable[eventuallyMeasurableSpace (F t) (ae μ)]
      (Brownian.obs B.toIsPreBrownianReal i) from
        hm.eventuallyMeasurable_of_eventuallyEq (Brownian.obs_eq B.toIsPreBrownianReal i).symm).comap_le
  intro A ha
  obtain ⟨E,hE,he⟩ := hh A ha
  obtain ⟨D,hD,hd⟩ := hu E hE
  exact ⟨D,hD,he.trans hd⟩

theorem event (ht : t ≤ 1) (hu : C.time t = (u:ℝ)) {A : Set Ω}
    (ha : MeasurableSet[Stochastic.past H u] A) :
    ∃ E, MeasurableSet[F t] E ∧ A =ᵐ[μ] E := by
  obtain ⟨A',ha',he⟩ := Stochastic.event H ha
  have hs := h.history ht
  rw [hu] at hs
  obtain ⟨E,hE,he'⟩ := hs A' ha'
  exact ⟨E,hE,he.trans he'⟩

theorem observed (ht : t ≤ 1) (hu : C.time t = (u:ℝ)) {X : Lp ℝ 2 μ}
    (hx : X ∈ (Bridge.filtration H).space u) :
    AEStronglyMeasurable[F t] X μ := by
  have hm : AEStronglyMeasurable[(natural H).sigma u] (⇑X) μ :=
    mem_lpMeas_iff_aestronglyMeasurable.mp hx
  have hs := h.history ht
  rw [hu] at hs
  have hi := (Lp.memLp X).integrable one_le_two
  have hj := Stochastic.joined (F.le t) ((natural H).le u) hs hi
  have hk := condExp_of_aestronglyMeasurable' (sup_le (F.le t) ((natural H).le u))
    (hm.mono le_sup_right) hi
  exact stronglyMeasurable_condExp.aestronglyMeasurable.congr (hj.trans hk)
end Aligned

end RegularCapacity.Physical
end
