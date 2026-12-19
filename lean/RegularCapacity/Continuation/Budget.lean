import RegularCapacity.Continuation.Cost
import RegularCapacity.Predictable.Differentiate

/-!
# Progressive control and the normalized budget of the continuation
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Continuation.Anchor

open MeasureTheory Filter Topology Set
open ProbabilityTheory Stochastic MathFin.ItoIntegralL2 Predictable
open scoped InnerProductSpace Real
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {B : NNReal → Ω → ℝ} {H : IsPreBrownianReal B μ}
variable {s t a b : NNReal} {D : Lp ℝ 2 μ} {P : Columns.Path}
variable (d : Anchor H) {A : Set Ω}
open Projection RegularCapacity.Positive Bridge Brownian

def volatility (D : Lp ℝ 2 μ) (t : NNReal) (ω : Ω) :=
  1 + Predictable.reaction (d.v D) (t,ω)

theorem range (D : Lp ℝ 2 μ) (t : NNReal) (ω : Ω) :
    d.volatility D t ω ∈ Icc (0:ℝ) 1 := by
  obtain ⟨hl,hu⟩ := Predictable.reaction_range (d.v D) (t,ω)
  unfold volatility
  exact ⟨by linarith,by linarith⟩

theorem predictable (D : Lp ℝ 2 μ) : IsStronglyPredictable d.joint (d.volatility D) := by
  let : MeasurableSpace (NNReal × Ω) := d.joint.predictable
  exact (measurable_const.add (Predictable.reaction_meas (d.v D))).stronglyMeasurable

theorem progressive (D : Lp ℝ 2 μ) : IsStronglyProgressive d.joint (d.volatility D) :=
  (d.predictable D).isStronglyProgressive

theorem volatility_eq (hd : Tightness.Optimum (RegularCapacity.Positive.natural H) (endpoint H) P D) :
    ⇑(d.sigma D) =ᵐ[d.ν] Function.uncurry (d.volatility D) := by
  let : MeasurableSpace (NNReal × Ω) := d.joint.predictable
  filter_upwards [Lp.coeFn_add d.one (d.v D),d.one_eq,
    Predictable.reaction_eq (d.bounded hd)] with z ha hb hc
  rw [sigma,ha,Pi.add_apply,hb,← hc]
  rfl

theorem pointwise_cost (hd : Tightness.Optimum (RegularCapacity.Positive.natural H) (endpoint H) P D)
    (hc : Slack.Transition (capacityAt P.h - row H D) d.q) :
    ∀ᵐ x ∂volume, x ∈ Ioo (0:ℝ) 1 →
      Canonical.value * Predictable.power (d.v D) x ≤ (tail P d.q).h x ^ 2 := by
  refine Predictable.density_le (Predictable.power_integrable (d.v D))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
      ((tail P d.q).integrable_sq 0 1)) ?_
  intro x y hx hxy hy
  let u : NNReal := ⟨x,hx⟩
  let w : NNReal := ⟨y,hx.trans hxy⟩
  have hu : u ≤ w := NNReal.coe_le_coe.mp hxy
  have hw : w ≤ 1 := NNReal.coe_le_coe.mp (by rw [NNReal.coe_one]; exact hy)
  have he := d.local_bound hc hu hw
  rw [Predictable.band_real hu hw (d.bounded hd)] at he
  rw [intervalIntegral.integral_of_le hxy,intervalIntegral.integral_of_le hxy]
  rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hu)] at he
  exact he

theorem budget (hd : Tightness.Optimum (RegularCapacity.Positive.natural H) (endpoint H) P D)
    (hc : Slack.Transition (capacityAt P.h - row H D) d.q) :
    ∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) 1),
      √Canonical.value * √(∫ ω, (1-d.volatility D x.toNNReal ω)^2 ∂μ) ≤ (tail P d.q).h x := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc,ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [d.pointwise_cost hd hc] with x hx
  intro hu
  rw [← Real.sqrt_mul Canonical.maximum.1.1.le,Real.sqrt_le_iff]
  refine ⟨((tail P d.q).range x).1,?_⟩
  simpa only [volatility,sub_add_cancel_left,neg_sq,Predictable.power] using hx hu

end RegularCapacity.Continuation.Anchor
end
