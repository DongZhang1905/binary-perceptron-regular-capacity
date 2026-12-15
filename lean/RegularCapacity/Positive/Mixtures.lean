import RegularCapacity.Columns.Join

/-!
# Probability laws for an explicit feasible column

Use elementary mixtures, point masses and continuous densities on
the column interval. Only positivity on the interval is required.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Positive

open MeasureTheory Set Filter Topology
open Columns

def point (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) : Law where
  μ := Measure.dirac x
  probability := by infer_instance
  support := by simpa using hx

theorem point_eval (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) (f : ℝ → ℝ) :
    (point x hx).eval f = f x := integral_dirac f x

def mix (M N : Law) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : Law where
  μ := ENNReal.ofReal (1-t) • M.μ + ENNReal.ofReal t • N.μ
  probability := by
    constructor
    rw [add_apply,smul_apply,smul_apply,measure_univ,measure_univ,
      smul_eq_mul,smul_eq_mul,mul_one,mul_one,← ENNReal.ofReal_add
        (sub_nonneg.mpr ht.2) ht.1,sub_add_cancel,ENNReal.ofReal_one]
  support := by
    rw [ae_iff,add_apply,smul_apply,smul_apply,ae_iff.mp M.support,
      ae_iff.mp N.support,smul_zero,smul_zero,add_zero]

theorem mix_eval (M N : Law) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    {f : ℝ → ℝ} (hf : Continuous f) :
    (mix M N t ht).eval f = (1-t)*M.eval f+t*N.eval f := by
  simp only [mix,Law.eval]
  rw [integral_add_measure ((M.integrable hf).smul_measure ENNReal.ofReal_ne_top)
    ((N.integrable hf).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure,integral_smul_measure,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2),ENNReal.toReal_ofReal ht.1,
    smul_eq_mul,smul_eq_mul]

abbrev box : Measure ℝ := volume.restrict (Ioc (-1:ℝ) 1)

structure Weight (w : ℝ → ℝ) : Prop where
  continuous : Continuous w
  nonneg : ∀ x ∈ Icc (-1:ℝ) 1, 0 ≤ w x
  mass : (∫ x in (-1:ℝ)..1, w x) = 1

namespace Weight

variable {w : ℝ → ℝ} (h : Weight w)

include h in
theorem positive : 0 ≤ᵐ[box] w := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact h.nonneg x ⟨hx.1.le,hx.2⟩

include h in
def law : Law where
  μ := box.withDensity (fun x => ENNReal.ofReal (w x))
  probability := by
    constructor
    have hi : Integrable w box :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le
        (by norm_num : (-1:ℝ) ≤ 1)).mp (h.continuous.intervalIntegrable _ _)
    rw [withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi h.positive,box,
      ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),h.mass,
      ENNReal.ofReal_one]
  support := by
    rw [ae_withDensity_iff h.continuous.measurable.ennreal_ofReal]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact fun _ => ⟨hx.1.le,hx.2⟩

theorem eval (f : ℝ → ℝ) :
    h.law.eval f = ∫ x in (-1:ℝ)..1, w x*f x := by
  rw [Law.eval,law]
  dsimp only
  rw [integral_withDensity_eq_integral_toReal_smul
    h.continuous.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  apply integral_congr_ae
  filter_upwards [h.positive] with x hx
  exact congrArg (fun a => a*f x) (ENNReal.toReal_ofReal hx)

end Weight
end RegularCapacity.Positive
end
