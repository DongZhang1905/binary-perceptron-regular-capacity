import RegularCapacity.Flow.Stein
import RegularCapacity.Columns.Laws

/-!
# Representing a nonnegative random weight by a speed and a probability law
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Flow

open MeasureTheory Filter Topology Set
open ProbabilityTheory Columns
open scoped Real
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X w : Ω → ℝ} {p : ℝ → ℝ}

def maps (μ : Measure Ω) [IsProbabilityMeasure μ] (hm : Measurable X)
    (hx : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ 1) : Law where
  μ := μ.map X
  probability := ⟨by simp [Measure.map_apply hm]⟩
  support := by
    apply (ae_map_iff hm.aemeasurable (p := fun y : ℝ => y ∈ Icc (-1:ℝ) 1) measurableSet_Icc).mpr
    exact hx.mono fun ω h => abs_le.mp h

theorem maps_eval (hm : Measurable X) (hx : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ 1) (hp : Continuous p) :
    (maps μ hm hx).eval p = ∫ ω, p (X ω) ∂μ :=
  integral_map hm.aemeasurable hp.aestronglyMeasurable

theorem weight_exists (hm : Measurable X) (hx : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ 1)
    (hw : Measurable w) (hi : Integrable w μ) (hn : ∀ᵐ ω ∂μ, 0 ≤ w ω) :
    ∃ N : Law, ∀ p : ℝ → ℝ, Continuous p →
      (∫ ω, w ω ∂μ)*N.eval p = ∫ ω, p (X ω)*w ω ∂μ := by
  let a := ∫ ω, w ω ∂μ
  have ha : 0 ≤ a := integral_nonneg_of_ae hn
  rcases ha.eq_or_lt with h|h
  · have hz := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp h.symm
    refine ⟨maps μ hm hx,fun p _ => ?_⟩
    rw [← show (0:ℝ) = ∫ ω, w ω ∂μ from h,zero_mul]
    exact (integral_eq_zero_of_ae (hz.mono fun ω hh => by simp [hh])).symm
  let u := fun ω => w ω/a
  let ν := μ.withDensity (fun ω => ENNReal.ofReal (u ω))
  have hu : ∀ᵐ ω ∂μ, 0 ≤ u ω := hn.mono fun ω ho => div_nonneg ho h.le
  have hp : IsProbabilityMeasure ν := by
    constructor
    unfold ν u
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hi.div_const a) hu,integral_div]
    exact (congrArg ENNReal.ofReal (div_self h.ne')).trans ENNReal.ofReal_one
  have hx' : ∀ᵐ ω ∂ν, ‖X ω‖ ≤ 1 := hx.filter_mono (withDensity_absolutelyContinuous μ _).ae_le
  refine ⟨maps ν hm hx',fun p hp => ?_⟩
  rw [maps_eval hm hx' hp,integral_withDensity_eq_integral_toReal_smul
    (hw.div_const a).ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hu] with ω hh
  change 0 ≤ w ω/a at hh
  simp only [ENNReal.toReal_ofReal hh,smul_eq_mul]
  change a*(w ω/a*p (X ω)) = _
  field_simp

end RegularCapacity.Flow
end
