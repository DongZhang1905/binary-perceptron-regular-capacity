import RegularCapacity.Endpoint.SmoothedCost

/-!
# Smoothing an identified row law

Let the row reference measure be the sum of the state law and the
variance measure. The state density m is then bounded by one. Its
multiple by the reference speed q is the first density in the loss.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Endpoint

open Spectral

open MeasureTheory Filter Topology

structure RowLaw (R : Rates) (q : ℝ) (m : ℝ → ℝ) : Prop where
  density : Density m
  speed : 0 ≤ q
  reference : R.r = fun x => q*m x
  probability : R.ν.real Set.univ = 1
  law : R.ν = R.row.withDensity (fun x => ((m x).toNNReal : ENNReal))
  measurable : Measurable R.g

namespace RowLaw

variable {R : Rates} {q : ℝ} {m : ℝ → ℝ}

theorem integral (h : RowLaw R q m) (f : ℝ → ℝ) :
    (∫ x, f x ∂R.ν) = ∫ x, f x*m x ∂R.row := by
  rw [h.law,integral_withDensity_eq_integral_smul h.density.measurable.real_toNNReal]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    simp only [NNReal.smul_def,Real.coe_toNNReal _ (h.density.bounds x).1,smul_eq_mul,mul_comm]

theorem integrable (h : RowLaw R q m) {f : ℝ → ℝ} (hf : Integrable f R.ν) :
    Integrable (fun x => f x*m x) R.row := by
  rw [h.law,integrable_withDensity_iff_integrable_smul h.density.measurable.real_toNNReal] at hf
  apply hf.congr
  exact Eventually.of_forall fun x => by
    simp only [NNReal.smul_def,Real.coe_toNNReal _ (h.density.bounds x).1,smul_eq_mul,mul_comm]

theorem flux (h : RowLaw R q m) : Flux R.row q m R.g R.s := by
  have hm : (∫ x, m x ∂R.row) = 1 := by
    simpa [h.probability] using (h.integral (fun _ => 1)).symm
  refine ⟨h.speed,fun x => (h.density.bounds x).1,fun x => (R.variance.bounds x).1,hm,
    h.density.integrable _,R.variance.integrable _,h.measurable,
    h.integrable R.drift.integrable_sq,?_⟩
  simpa only [h.reference] using loss_integrable R.row R.reference R.variance

theorem flat (h : RowLaw R q m) (hz : R.P = 0) :
    ∀ᵐ x ∂R.row, R.g x*m x = 0 := by
  have hf : ∀ᵐ x ∂R.ν, R.g x = 0 := R.flat hz
  rw [h.law,ae_withDensity_iff h.density.measurable.real_toNNReal.coe_nnreal_ennreal] at hf
  filter_upwards [hf] with x hx
  by_cases hp : m x = 0
  · rw [hp,mul_zero]
  have hpos := lt_of_le_of_ne (h.density.bounds x).1 (Ne.symm hp)
  rw [hx (by simpa using hpos),zero_mul]


variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]
variable {K : ℝ → Y → ℝ}

theorem budget (h : RowLaw R q m) (hK : Smoothing ν K)
    (hb : R.a*R.cost ≤ R.budget) :
    R.a*(∫ y, Flux.cost R.row K m R.g R.s R.p R.P q y ∂ν) ≤ R.budget := by
  have hu := (h.flux.cost_le hK R.clock.le R.speed).2
  apply le_trans (mul_le_mul_of_nonneg_left hu R.load)
  simpa only [Rates.cost,h.integral (fun x => R.g x^2),h.reference] using hb

theorem smoothed {μ : Measure ℝ} {Z : ℝ → Rates} {s : ℝ → ℝ} {w : ℝ → ℝ → ℝ}
    (h : ∀ᵐ t ∂μ, RowLaw (Z t) (s t) (w t))
    (hK : Smoothing ν K)
    (hb : ∀ᵐ t ∂μ, (Z t).a*(Z t).cost ≤ (Z t).budget) :
    ∀ᵐ t ∂μ, let U := Z t
      (∫ y, smooth U.row K (w t) y ∂ν) = 1 ∧
      (U.P = 0 → ∀ y, smoothedDrift U.row K (w t) U.g y = 0) ∧
      U.a*(∫ y, Flux.cost U.row K (w t) U.g U.s U.p U.P (s t) y ∂ν) ≤ U.budget := by
  filter_upwards [h,hb] with t ht ht'
  exact ⟨ht.flux.law_preserved hK,fun hz => Flux.flat (ht.flat hz), ht.budget hK ht'⟩

end RowLaw

end RegularCapacity.Endpoint
end
