import RegularCapacity.Predictable.Rectangles
import MathFin.Probability.Brownian.Ito.TimeMeasureIntegral

/-!
# Predictable representatives and their second moments in real time
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Predictable

open MeasureTheory Filter Topology Set
open MathFin.FilteredIto.CommonPredictable
open scoped InnerProductSpace
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {F : Filtration NNReal m} {T s t : NNReal} {A : Set Ω}
open MathFin.ItoIntegralL2
variable {f : Space μ F 1}

def reaction (f : Space μ F 1) (z : NNReal × Ω) := max (-1:ℝ) (min 0 (f z))

omit [IsProbabilityMeasure μ] in
theorem reaction_range (f : Space μ F 1) (z : NNReal × Ω) : reaction f z ∈ Icc (-1:ℝ) 0 :=
  ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

omit [IsProbabilityMeasure μ] in
theorem reaction_meas (f : Space μ F 1) :
    Measurable[F.predictable] (reaction f) := by
  let : MeasurableSpace (NNReal × Ω) := F.predictable
  exact measurable_const.max (measurable_const.min (Lp.stronglyMeasurable f).measurable)

omit [IsProbabilityMeasure μ] in
theorem reaction_eq (hf : ∀ᵐ z ∂domain μ F 1, f z ∈ Icc (-1:ℝ) 0) : reaction f =ᵐ[domain μ F 1] ⇑f := by
  filter_upwards [hf] with z hz
  exact (congrArg (max (-1:ℝ)) (min_eq_right hz.2)).trans (max_eq_right hz.1)

omit [IsProbabilityMeasure μ] in
theorem reaction_sq (f : Space μ F 1) (z : NNReal × Ω) : ‖reaction f z ^ 2‖ ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := reaction_range f z
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith

def power (f : Space μ F 1) (x : ℝ) := ∫ ω, reaction f (x.toNNReal,ω)^2 ∂μ

theorem power_meas (f : Space μ F 1) : Measurable (power f) := by
  have hm := (reaction_meas f).mono F.predictable_le_prod le_rfl
  exact Bridge.meas_marginal μ
    (f := fun z : ℝ × Ω => reaction f (z.1.toNNReal,z.2)^2)
    ((hm.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)).pow_const 2)

theorem power_bound (f : Space μ F 1) (x : ℝ) : ‖power f x‖ ≤ 1 :=
  Flow.bounded_integral (fun _ => reaction_sq f _)

theorem power_integrable (f : Space μ F 1) : IntervalIntegrable (power f) volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
    (Flow.integ (power_meas f) (power_bound f))

theorem band_real (hs : s ≤ t) (ht : t ≤ 1)
    (hf : ∀ᵐ z ∂domain μ F 1, f z ∈ Icc (-1:ℝ) 0) :
    (∫ z in Ioc s t ×ˢ (univ : Set Ω), f z^2 ∂domain μ F 1) =
      ∫ x in (s:ℝ)..(t:ℝ), power f x := by
  let R := fun z => reaction f z^2
  have hx : (∫ z in Ioc s t ×ˢ (univ : Set Ω), f z^2 ∂domain μ F 1) =
      ∫ z in Ioc s t ×ˢ (univ : Set Ω), R z ∂domain μ F 1 := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (reaction_eq hf)] with z hz
    exact congrArg (· ^ 2) hz.symm
  have hm : Measurable[F.predictable] R := (reaction_meas f).pow_const _
  have hi : Integrable R ((timeMeasureT 1).prod μ) :=
    Flow.integ (hm.mono F.predictable_le_prod le_rfl) (reaction_sq f)
  rw [hx,domain,trimMeasureT,
    ← setIntegral_trim F.predictable_le_prod hm.stronglyMeasurable
      (measurableSet_predictable_Ioc_prod s t MeasurableSet.univ),
    setIntegral_prod _ hi.integrableOn,Measure.restrict_univ,timeMeasureT,
    Measure.restrict_restrict_of_subset (Ioc_subset_Ioc (show 0 ≤ s by positivity) ht),
    ← setIntegral_timeMeasure_Ioc_eq_intervalIntegral hs]
  simp only [power,Real.toNNReal_coe]
  rfl

end RegularCapacity.Predictable
end
