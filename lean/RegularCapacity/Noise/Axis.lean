import RegularCapacity.ScalarScale.Ratio

/-!
# The time marginal of the predictable measure and the deterministic Itô isometry
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Noise

open MeasureTheory Filter Topology Set
open ProbabilityTheory Projection ScalarClock
open Stochastic (Integrand ito)
open scoped InnerProductSpace
open MathFin.FilteredIto.CommonPredictable
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : NNReal → Ω → ℝ} (H : IsPreBrownianReal W μ) {s t : ℝ}

abbrev Space := Lp ℝ 2 timeMeasure

theorem axis : @MeasurePreserving (NNReal × Ω) ℝ (Stochastic.past H).predictable _ (fun z : NNReal × Ω => (z.1:ℝ))
    (Stochastic.ν H) timeMeasure := by
  have hf := measurePreserving_fst (μ := timeMeasureT 1) (ν := μ)
  have hp : MeasurePreserving ((↑) : NNReal → ℝ) (timeMeasureT 1) timeMeasure :=
    ⟨NNReal.continuous_coe.measurable,Carry.time_law⟩
  have he (A : Set ℝ) (ha : MeasurableSet A) := (hp.comp hf).measure_preimage ha.nullMeasurableSet
  let : MeasurableSpace (NNReal × Ω) := (Stochastic.past H).predictable
  refine ⟨ScalarRow.time_measurable H,?_⟩
  ext S hS
  rw [Measure.map_apply (ScalarRow.time_measurable H) hS]
  erw [trim_measurableSet_eq (Stochastic.past H).predictable_le_prod
      (ScalarRow.time_measurable H hS)]
  exact he S hS

def deterministic : Space →ₗᵢ[ℝ] Integrand H := by
  let : MeasurableSpace (NNReal × Ω) := (Stochastic.past H).predictable
  exact observation (axis H)

theorem deterministic_ae (u : Space) :
    ⇑(deterministic H u) =ᵐ[Stochastic.ν H] fun z => u z.1 := by
  let : MeasurableSpace (NNReal × Ω) := (Stochastic.past H).predictable
  exact Lp.coeFn_compMeasurePreserving u (axis H)

def integrate : Space →ₗᵢ[ℝ] Lp ℝ 2 μ where
  toLinearMap := (ito H).toLinearMap.comp (deterministic H).toLinearMap
  norm_map' u := (Stochastic.norm H _).trans ((deterministic H).norm_map u)

def head (t : ℝ) : Space := indicatorConstLp 2 (measurableSet_Iic (a := t))
  (measure_ne_top _ _) (1:ℝ)

theorem head_ae (t : ℝ) : ⇑(head t) =ᵐ[timeMeasure] (Iic t).indicator (fun _ => (1:ℝ)) :=
  indicatorConstLp_coeFn

end RegularCapacity.Noise
end

/-!
# Initial intervals determine all deterministic integrands
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Noise

open MeasureTheory Filter Topology Set
open ProbabilityTheory Projection ScalarClock
open scoped InnerProductSpace
variable {s t : ℝ} {u v : Space}

theorem head_inner (u : Space) (t : ℝ) :
    ⟪u,head t⟫_ℝ = ∫ r in Iic t, u r ∂timeMeasure :=
  Predictable.integral_test u ⟨Iic t,measurableSet_Iic⟩

theorem tail {k : ℝ → ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (∫ r in Ioi t, k r ∂timeMeasure) = Slack.tail k t := by
  rw [Slack.tail,intervalIntegral.integral_of_le ht.2,timeMeasure,
    Measure.restrict_restrict measurableSet_Ioi]
  congr 2
  ext x
  simp only [mem_inter_iff,mem_Ioi,mem_Ioc]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,ht.1.trans_lt h.1,h.2⟩⟩

theorem zero_of_initial {k : ℝ → ℝ} (hi : Integrable k timeMeasure)
    (h : ∀ t ∈ Icc (0:ℝ) 1, (∫ r in Iic t, k r ∂timeMeasure) = 0) :
    k =ᵐ[timeMeasure] 0 := by
  have hu (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      Slack.tail k t = ∫ r, k r ∂timeMeasure := by
    have he := integral_add_compl (measurableSet_Iic (a := t)) hi
    rwa [h t ht,zero_add,compl_Iic,tail ht] at he
  have hd := Slack.tail_deriv_ae
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hi)
  filter_upwards [inside,ae_restrict_of_ae hd] with t ht he
  have hc : HasDerivAt (Slack.tail k) 0 t := by
    apply (hasDerivAt_const t (∫ r, k r ∂timeMeasure)).congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with r hr
    exact hu r hr
  exact neg_eq_zero.mp ((he (Ioo_subset_Icc_self ht)).unique hc)

theorem zero (h : ∀ t ∈ Icc (0:ℝ) 1, ⟪u,head t⟫_ℝ = 0) : u = 0 := by
  apply Lp.ext
  exact (zero_of_initial ((Lp.memLp u).integrable (by norm_num))
    (fun t ht => (head_inner u t).symm.trans (h t ht))).trans (Lp.coeFn_zero _ _ _).symm

theorem dense (S : Submodule ℝ Space) (hc : IsClosed (S : Set Space))
    (hs : ∀ t ∈ Icc (0:ℝ) 1, head t ∈ S) : S = ⊤ := by
  let : CompleteSpace S := hc.completeSpace_coe
  refine Submodule.orthogonal_eq_bot_iff.mp (eq_bot_iff.mpr fun u hu => ?_)
  rw [zero (u := u) (fun t ht => (S.mem_orthogonal' _).mp hu _ (hs t ht))]
  exact Submodule.zero_mem _

theorem extend {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Space →L[ℝ] E) (S : Submodule ℝ E) (hc : IsClosed (S : Set E))
    (hs : ∀ t ∈ Icc (0:ℝ) 1, L (head t) ∈ S) (u : Space) : L u ∈ S := by
  change u ∈ S.comap L.toLinearMap
  rw [dense (S.comap L.toLinearMap) (hc.preimage L.continuous) hs]
  exact Submodule.mem_top

end RegularCapacity.Noise
end

/-!
# Integrating the indicator of an initial interval recovers the observed Brownian coordinate
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Noise

open MeasureTheory Filter Topology Set
open ProbabilityTheory Projection ScalarClock
open Stochastic (Integrand ito)
open scoped InnerProductSpace
open MathFin.FilteredIto.CommonPredictable
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : NNReal → Ω → ℝ} (H : IsPreBrownianReal W μ) {s t : ℝ}

theorem expected (u : Space) :
    (∫ ω, integrate H u ω ∂μ) = 0 :=
  MathFin.ItoIntegralProcessGeneral.integral_itoIntegralCLM (Stochastic.motionPath H) 1
    H.measurable_mk (deterministic H u)

theorem indicator {t : NNReal} (ht : t ≤ 1) :
    deterministic H (head t) = Predictable.block (F := Stochastic.past H)
      μ (show 0 ≤ t by positivity) ht MeasurableSet.univ := by
  apply Lp.ext
  let : MeasurableSpace (NNReal × Ω) := (Stochastic.past H).predictable
  filter_upwards [deterministic_ae H (head t),(axis H).quasiMeasurePreserving.ae (head_ae t),
    ae_fst_mem_Ioc_trimMeasureT (μ := μ) 1 (Stochastic.past H),
    Predictable.block_eq (F := Stochastic.past H) (μ := μ) (show 0 ≤ t by positivity) ht
      MeasurableSet.univ] with z hz hh hu hb
  rw [hz,hb,hh]
  by_cases he : z.1 ≤ t <;> simp [Set.indicator,hu.1,he]

theorem observed {t : NNReal} (ht : t ≤ 1) :
    ⇑(integrate H (head t)) =ᵐ[μ] W t := by
  change ⇑(ito H (deterministic H (head t))) =ᵐ[μ] W t
  rw [indicator H ht]
  refine (Stochastic.step_integral H _ _ _).trans ?_
  filter_upwards [(Stochastic.coincide H t).trans (Brownian.obs_eq H t).symm,
    (Stochastic.coincide H 0).trans (Brownian.obs_eq H 0).symm,H.eval_zero_ae_eq_zero]
    with ω ht' hz h₀
  simp [ht',hz,h₀]

theorem last : integrate H (head 1) = Positive.endpoint H := by
  apply Lp.ext
  have he := observed H (le_refl 1)
  rw [NNReal.coe_one] at he
  exact he.trans (Positive.endpoint_ae H).symm

end RegularCapacity.Noise
end
