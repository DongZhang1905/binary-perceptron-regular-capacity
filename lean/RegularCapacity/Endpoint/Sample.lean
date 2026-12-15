import RegularCapacity.Endpoint.RowLaw

/-!
# A sample with the smoothed row law

The law is specified by equality of measures. Testing this equality
recovers both components of the cost and the total variance.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Endpoint

open Spectral

open MeasureTheory Filter

variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
variable {ν : Measure Ω} {κ : Measure Y} {K : ℝ → Y → ℝ}
variable {R : Rates} {m : ℝ → ℝ} {q : ℝ} {b v : Lp ℝ 2 ν}

theorem Smoothing.measurable_smooth (h : Smoothing κ K)
    {f : ℝ → ℝ} (hf : Measurable f) (μ : Measure ℝ) [SFinite μ] :
    Measurable (smooth μ K f) :=
  (h.measurable.mul (hf.comp measurable_fst)).stronglyMeasurable.integral_prod_left'
    (μ := μ) |>.measurable

structure Sample (R : Rates) (q : ℝ) (m : ℝ → ℝ) (κ : Measure Y) (K : ℝ → Y → ℝ)
    (b v : Lp ℝ 2 ν) where
  state : Ω → Y
  measurable : AEMeasurable state ν
  law : Measure.map state ν =
    κ.withDensity (fun y => ENNReal.ofReal (smooth R.row K m y))
  drift : ∀ᵐ ω ∂ν, b ω = smoothedDrift R.row K m R.g (state ω)
  diffusion : ∀ᵐ ω ∂ν, v ω = √(smoothedVariance R.row K m R.s (state ω))

namespace Sample

variable (h : Sample R q m κ K b v)
variable (hl : RowLaw R q m) (hK : Smoothing κ K)

include hl hK in
theorem integral {f : Y → ℝ} (hf : Measurable f) :
    (∫ ω, f (h.state ω) ∂ν) = ∫ y, smooth R.row K m y*f y ∂κ := by
  rw [← integral_map h.measurable hf.aestronglyMeasurable,h.law,
    integral_withDensity_eq_integral_toReal_smul
      (hK.measurable_smooth hl.density.measurable R.row).ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    dsimp only
    rw [ENNReal.toReal_ofReal (hl.flux.positive hK _).le,smul_eq_mul]

include hl hK h

theorem drift_sq :
    (∫ ω, b ω^2 ∂ν) = ∫ y, smooth R.row K m y*(smoothedDrift R.row K m R.g y)^2 ∂κ := by
  have hm := hK.measurable_smooth hl.density.measurable R.row
  have hg := hK.measurable_smooth (hl.measurable.mul hl.density.measurable) R.row
  refine Eq.trans ?_ (h.integral hl hK ((hg.div hm).pow_const 2))
  apply integral_congr_ae
  filter_upwards [h.drift] with ω hw
  exact congrArg (fun a : ℝ => a^2) hw

theorem shortfall_sq :
    (∫ ω, (max 0 (√q-v ω))^2 ∂ν) =
      ∫ y, smooth R.row K m y*loss q (smoothedVariance R.row K m R.s y) ∂κ := by
  have hm := hK.measurable_smooth hl.density.measurable R.row
  have hk := hK.measurable_smooth R.variance.measurable R.row
  have hf : Measurable (fun y => loss q (smoothedVariance R.row K m R.s y)) :=
    (measurable_const.max (measurable_const.sub (hk.div hm).sqrt)).pow_const 2
  refine Eq.trans ?_ (h.integral hl hK hf)
  apply integral_congr_ae
  filter_upwards [h.diffusion] with ω hw
  exact congrArg (fun a : ℝ => (max 0 (√q-a))^2) hw

variable [IsFiniteMeasure κ]

theorem variance :
    (∫ ω, v ω^2 ∂ν) = ∫ x, R.s x ∂R.row := by
  have hm := hK.measurable_smooth hl.density.measurable R.row
  have hk := hK.measurable_smooth R.variance.measurable R.row
  refine Eq.trans ?_ (hl.flux.second_moment hK)
  refine Eq.trans ?_ (h.integral hl hK ((hk.div hm).sqrt.pow_const 2))
  apply integral_congr_ae
  filter_upwards [h.diffusion] with ω hw
  exact congrArg (fun a : ℝ => a^2) hw

theorem charge (hb : R.a*R.cost ≤ R.budget) :
    R.a*((∫ ω, b ω^2 ∂ν)/R.P + (∫ ω, (max 0 (√q-v ω))^2 ∂ν)/R.p) ≤ R.budget := by
  rw [h.drift_sq hl hK,h.shortfall_sq hl hK,← integral_div,← integral_div,
    ← integral_add ((hl.flux.drift_energy hK).1.div_const _)
      ((hl.flux.variance_energy hK).1.div_const _)]
  have hu := hl.budget hK hb
  simp only [Flux.cost,mul_add,← mul_div_assoc] at hu
  exact hu

end Sample
end RegularCapacity.Endpoint
end
