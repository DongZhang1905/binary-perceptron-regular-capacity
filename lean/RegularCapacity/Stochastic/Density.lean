import RegularCapacity.Stochastic.Energy
import MathFin.Probability.Brownian.Ito.TimeMeasureIntegral

/-!
# The predictable square function gives the row density in real time
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Stochastic

open MeasureTheory Filter Topology Set
open ProbabilityTheory Projection RegularCapacity.Positive Brownian
open scoped InnerProductSpace
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {B : NNReal → Ω → ℝ} (H : IsPreBrownianReal B μ)
variable {D W : Lp ℝ 2 μ} {P : Columns.Path} {s t : NNReal}
open Bridge
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM MathFin.FilteredIto.CommonPredictable
open Predictable
open MathFin.ItoIntegralProcessGeneral
variable {f : Integrand H}

def reaction (f : Integrand H) (z : NNReal × Ω) := max (-1:ℝ) (min 0 (f z))

omit [IsProbabilityMeasure μ] in
theorem reaction_range (f : Integrand H) (z : NNReal × Ω) : reaction H f z ∈ Icc (-1:ℝ) 0 :=
  ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

omit [IsProbabilityMeasure μ] in
theorem reaction_meas (f : Integrand H) :
    Measurable[(past H).predictable] (reaction H f) := by
  let : MeasurableSpace (NNReal × Ω) := (past H).predictable
  exact measurable_const.max (measurable_const.min (Lp.stronglyMeasurable f).measurable)

theorem reaction_eq (hd : Tightness.Optimum (natural H) (endpoint H) P D)
    (hf : Represents H D f) : reaction H f =ᵐ[ν H] ⇑f := by
  filter_upwards [bounded H hd hf] with z hz
  exact (congrArg (max (-1:ℝ)) (min_eq_right hz.2)).trans (max_eq_right hz.1)

omit [IsProbabilityMeasure μ] in
theorem reaction_sq (f : Integrand H) (z : NNReal × Ω) : ‖reaction H f z ^ 2‖ ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := reaction_range H f z
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith

def power (f : Integrand H) (x : ℝ) := ∫ ω, reaction H f (x.toNNReal,ω)^2 ∂μ

theorem power_meas (f : Integrand H) : Measurable (power H f) := by
  have hm := (reaction_meas H f).mono (past H).predictable_le_prod le_rfl
  exact Bridge.meas_marginal μ
    (f := fun z : ℝ × Ω => reaction H f (z.1.toNNReal,z.2)^2)
    ((hm.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)).pow_const 2)

theorem power_bound (f : Integrand H) (x : ℝ) : ‖power H f x‖ ≤ 1 :=
  Flow.bounded_integral (fun _ => reaction_sq H f _)

theorem power_integrable (f : Integrand H) : IntervalIntegrable (power H f) volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
    (Flow.integ (power_meas H f) (power_bound H f))

theorem band_real (hs : s ≤ t) (ht : t ≤ 1)
    (hd : Tightness.Optimum (natural H) (endpoint H) P D) (hf : Represents H D f) :
    (∫ z in Ioc s t ×ˢ (univ : Set Ω), f z^2 ∂ν H) =
      ∫ x in (s:ℝ)..(t:ℝ), power H f x := by
  let R := fun z => reaction H f z^2
  have hx : (∫ z in Ioc s t ×ˢ (univ : Set Ω), f z^2 ∂ν H) =
      ∫ z in Ioc s t ×ˢ (univ : Set Ω), R z ∂ν H := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (reaction_eq H hd hf)] with z hz
    exact congrArg (· ^ 2) hz.symm
  have hm : Measurable[(past H).predictable] R := (reaction_meas H f).pow_const _
  have hi : Integrable R ((timeMeasureT 1).prod μ) :=
    Flow.integ (hm.mono (past H).predictable_le_prod le_rfl) (reaction_sq H f)
  rw [hx,ν,domain,trimMeasureT,
    ← setIntegral_trim (past H).predictable_le_prod hm.stronglyMeasurable
      (measurableSet_predictable_Ioc_prod s t MeasurableSet.univ),
    setIntegral_prod _ hi.integrableOn,Measure.restrict_univ,timeMeasureT,
    Measure.restrict_restrict_of_subset (Ioc_subset_Ioc (show 0 ≤ s by positivity) ht),
    ← setIntegral_timeMeasure_Ioc_eq_intervalIntegral hs]
  simp only [power,Real.toNNReal_coe]
  rfl

end RegularCapacity.Stochastic
end
