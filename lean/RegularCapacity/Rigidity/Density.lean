import RegularCapacity.Rigidity.Probe

/-!
# A bounded change of measure with unchanged original marginal
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Rigidity

open MeasureTheory Filter Topology Set
open Columns Flow Connector
open Smoothing (normal)
open scoped Real
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X G Y W : Ω → ℝ} {M N : Law} {F : Signal}

def perturb (W : Ω → ℝ) (z : Ω × ℝ) := W z.1 * cap z.2
def d (W : Ω → ℝ) (z : Ω × ℝ) := 1 + perturb W z
def bias (μ : Measure Ω) (W : Ω → ℝ) :=
  (μ.prod normal).withDensity (fun z => ENNReal.ofReal (d W z))

omit [IsProbabilityMeasure μ] in
theorem bounded (h : Bounded μ W) : Bounded (μ.prod normal) (perturb W) := by
  refine ⟨(h.measurable.comp measurable_fst).mul (cap_meas.comp measurable_snd),?_⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h.bound] with z hz
  rw [perturb,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (cap_bound _)).trans hz

omit [IsProbabilityMeasure μ] in
theorem measurable_d (h : Bounded μ W) : Measurable (d W) :=
  measurable_const.add (bounded h).measurable

omit [IsProbabilityMeasure μ] in
theorem nonneg (h : Bounded μ W) : ∀ᵐ z ∂μ.prod normal, 0 ≤ d W z := by
  filter_upwards [(bounded h).bound] with z hz
  have hh : -1 ≤ perturb W z := (abs_le.mp hz).1
  unfold d
  linarith

omit [IsProbabilityMeasure μ] in
theorem change (h : Bounded μ W) {p : Ω × ℝ → ℝ} (hi : Integrable p (μ.prod normal)) :
    (∫ z, p z ∂bias μ W) =
      (∫ z, p z ∂μ.prod normal) + ∫ z, perturb W z*p z ∂μ.prod normal := by
  rw [bias,integral_withDensity_eq_integral_toReal_smul (measurable_d h).ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← integral_add hi (hi.bdd_mul (bounded h).measurable.aestronglyMeasurable (bounded h).bound)]
  apply integral_congr_ae
  filter_upwards [nonneg h] with z hz
  rw [ENNReal.toReal_ofReal hz,smul_eq_mul,d,add_mul,one_mul]

theorem probability (h : Bounded μ W) : IsProbabilityMeasure (bias μ W) := by
  have hi : Integrable (d W) (μ.prod normal) :=
    (integrable_const 1).add (bounded h).int
  have he : (∫ z, d W z ∂μ.prod normal) = 1 := by
    unfold d
    rw [integral_add (integrable_const _) (bounded h).int]
    simp [perturb,integral_prod_mul,zero]
  constructor
  rw [bias,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (nonneg h),he,ENNReal.ofReal_one]

end RegularCapacity.Rigidity
end
