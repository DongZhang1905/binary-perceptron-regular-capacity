import RegularCapacity.Subpath.GridLimit
import RegularCapacity.Innovation.Adjoint
import RegularCapacity.Carry.Maximum

/-!
# Mean and quadratic rates on any enlarged Brownian filtration
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Leaf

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

def rate (f : Space μ F 1) (a : ℝ) := ∫ ω, f (a.toNNReal,ω) ^ 2 ∂μ
def mean (f : Space μ F 1) (a : ℝ) := ∫ ω, f (a.toNNReal,ω) ∂μ

theorem band {R : NNReal × Ω → ℝ} (hm : Measurable[F.predictable] R)
    (hi : Integrable R ((timeMeasureT 1).prod μ)) (hs : s ≤ t) (ht : t ≤ 1) :
    (∫ z in Ioc s t ×ˢ (univ : Set Ω), R z ∂domain μ F 1) =
      ∫ x in Ioc (s:ℝ) t, ∫ ω, R (x.toNNReal,ω) ∂μ := by
  refine (setIntegral_trim (μ := (timeMeasureT 1).prod μ) F.predictable_le_prod hm.stronglyMeasurable
    (measurableSet_predictable_Ioc_prod s t MeasurableSet.univ)).symm.trans ?_
  rw [setIntegral_prod _ hi.integrableOn,Measure.restrict_univ,timeMeasureT,
    Measure.restrict_restrict_of_subset (Ioc_subset_Ioc (show 0 ≤ s by positivity) ht),
    ← intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hs),
    ← setIntegral_timeMeasure_Ioc_eq_intervalIntegral hs]
  simp only [Real.toNNReal_coe]

theorem linear (f : Space μ F 1) (hs : s ≤ t) (ht : t ≤ 1) :
    (∫ z in Ioc s t ×ˢ (univ : Set Ω), f z ∂domain μ F 1) =
      ∫ x in Ioc (s:ℝ) t, mean f x :=
  band (Lp.stronglyMeasurable f).measurable
    ((memLp_prod_of_lp 1 F f).integrable one_le_two) hs ht

theorem quadratic (f : Space μ F 1) (hs : s ≤ t) (ht : t ≤ 1) :
    (∫ z in Ioc s t ×ˢ (univ : Set Ω), f z ^ 2 ∂domain μ F 1) =
      ∫ x in Ioc (s:ℝ) t, rate f x :=
  band ((Lp.stronglyMeasurable f).measurable.pow_const 2)
    (memLp_prod_of_lp 1 F f).integrable_sq hs ht

theorem mean_int (f : Space μ F 1) : Integrable (mean f) timeMeasure := by
  rw [ScalarClock.timeMeasure,← Carry.time_law,measurableEmbedding_nnrealCoe.integrable_map_iff]
  simpa only [Function.comp_def,mean,Real.toNNReal_coe] using
    ((memLp_prod_of_lp 1 F f).integrable one_le_two).integral_prod_left

theorem rate_int (f : Space μ F 1) : Integrable (rate f) timeMeasure := by
  rw [ScalarClock.timeMeasure,← Carry.time_law,measurableEmbedding_nnrealCoe.integrable_map_iff]
  simpa only [Function.comp_def,rate,Real.toNNReal_coe] using
    (memLp_prod_of_lp 1 F f).integrable_sq.integral_prod_left

theorem square (f : Space μ F 1) : ∀ᵐ t ∂timeMeasure, mean f t ^ 2 ≤ rate f t := by
  rw [ScalarClock.timeMeasure,← Carry.time_law,measurableEmbedding_nnrealCoe.ae_map_iff]
  have hi := memLp_prod_of_lp 1 F f
  filter_upwards [hi.integrable_sq.prod_right_ae,hi.aestronglyMeasurable.prodMk_left]
    with t ht hm
  have h := (memLp_two_iff_integrable_sq hm).mpr ht
  have he := (abs_integral_le_integral_abs (μ := μ)
    (f := fun ω => f (t,ω))).trans (Endpoint.mean_abs_le h)
  have hb := (Real.le_sqrt (abs_nonneg _) (integral_nonneg fun _ => sq_nonneg _)).mp he
  rw [sq_abs] at hb
  rwa [mean,rate,Real.toNNReal_coe]

end RegularCapacity.Leaf
end

/-!
# Conditional states of a terminal sign in the enlarged filtration
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Leaf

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
variable (B : IsFilteredPreBrownian W F μ) (g : Space μ F 1)

def state (s : NNReal) := μ[⇑(J B g) | F s]

def Sign (B : IsFilteredPreBrownian W F μ) (f : Space μ F 1) : Prop :=
  ∀ᵐ ω ∂μ, J B f ω ∈ ({-1,1} : Set ℝ)

theorem known (s : NNReal) : Measurable[F s] (state B g s) :=
  stronglyMeasurable_condExp.measurable

theorem measurable (s : NNReal) : Measurable (state B g s) :=
  (known B g s).mono (F.le s) le_rfl

theorem inside (h : Sign B g) (s : NNReal) :
    ∀ᵐ ω ∂μ, state B g s ω ∈ Icc (-1:ℝ) 1 := by
  have ht : ∀ᵐ ω ∂μ, J B g ω ∈ Icc (-1:ℝ) 1 := by
    filter_upwards [h] with ω hw
    rcases hw with h|h
    · rw [h];norm_num
    rw [show J B g ω = 1 from h];norm_num
  have hi := (Lp.memLp (J B g)).integrable (by norm_num : (1:ENNReal) ≤ 2)
  have hl := condExp_mono (m := F s) (integrable_const (-1:ℝ)) hi (ht.mono fun _ h => h.1)
  have hu := condExp_mono (m := F s) hi (integrable_const (1:ℝ)) (ht.mono fun _ h => h.2)
  rw [condExp_const (F.le s)] at hl hu
  filter_upwards [hl,hu] with ω ha hb
  exact ⟨ha,hb⟩

def law (h : Sign B g) (x : ℝ) : Law where
  μ := μ.map (state B g x.toNNReal)
  probability := ⟨by simp [Measure.map_apply (measurable B g _)]⟩
  support := (ae_map_iff (measurable B g _).aemeasurable measurableSet_Icc).mpr (inside B g h _)

theorem preserves (h : Sign B g) (s : NNReal) :
    MeasurePreserving (state B g s) μ (law B g h s).μ := by
  refine ⟨measurable B g s,?_⟩
  simp only [law,Real.toNNReal_coe]

theorem condition (hs : s ≤ t) :
    μ[state B g t | Connector.info (state B g s)] =ᵐ[μ] state B g s := by
  have hi : Connector.info (state B g s) ≤ F s := (known B g s).comap_le
  have hx : StronglyMeasurable[Connector.info (state B g s)] (state B g s) :=
    (Measurable.of_comap_le le_rfl).stronglyMeasurable
  have he : μ[state B g s | Connector.info (state B g s)] = state B g s :=
    condExp_of_stronglyMeasurable (hi.trans (F.le s)) hx integrable_condExp
  exact (condExp_condExp_of_le (hi.trans (F.mono hs)) (F.le t)).trans
    ((condExp_condExp_of_le hi (F.le s)).symm.trans he.eventuallyEq)

theorem moment (h : Sign B g) (hs : s ≤ 1) :
    (law B g h s).moment = ∫ r in Ioc 0 (s:ℝ), rate g r := by
  have hv := itoIntegralProcessGen_isMartingale B 1 B.measurable_eval g hs
  rw [itoProcessCLM_terminal_eq] at hv
  have hx := itoProcessCLM_norm_sq B hs B.measurable_eval g
  rw [quadratic g (show (0:NNReal) ≤ s by positivity) hs,NNReal.coe_zero,Projection.norm_sq] at hx
  rw [Law.moment,Law.eval,← Polarization.pull (preserves B g h s)
    (show Continuous (fun x : ℝ => x^2) by fun_prop).aestronglyMeasurable]
  exact (integral_congr_ae (hv.fun_comp (· ^ 2))).trans hx

end RegularCapacity.Leaf
end
