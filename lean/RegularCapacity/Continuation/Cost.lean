import RegularCapacity.Continuation.Step
import RegularCapacity.Innovation.Band

/-!
# Local energy after rescaling is at most the original expenditure on every interval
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

open Retiming

def changeD (D : Lp ℝ 2 μ) (a b : NNReal) : Lp ℝ 2 μ :=
  d.k • ((filtration H).predict (d.clock b) D - (filtration H).predict (d.clock a) D)

theorem energy (D : Lp ℝ 2 μ) (a b : NNReal) :
    (∫ z in Ioc a b ×ˢ (univ : Set Ω), d.v D z ^ 2 ∂d.ν) ≤ ‖d.changeD D a b‖^2 := by
  apply Innovation.cost d.brownian
  intro s t hu hs hv ht A ha
  obtain ⟨V,_,_,_,h,he⟩ := d.unscaled hs ht ha
  rw [v,Innovation.inner,he,d.pairing h,changeD,real_inner_smul_left,real_inner_smul_right,
    h.between (d.increasing.monotone hu) (d.increasing.monotone hv),sq,mul_assoc]

omit [IsProbabilityMeasure μ] in
theorem contact (hc : Slack.Transition (capacityAt P.h - row H D) d.q)
    (ht : t ≤ 1) : row H D (d.clock t) = (d.r : ℝ) * capacityAt (tail P d.q).h t := by
  have ht' : (t:ℝ) ≤ 1 := by exact_mod_cast ht
  have hx := hc.after (d.clock t) ⟨NNReal.coe_le_coe.2 (d.after t),by exact_mod_cast d.within ht⟩
  rw [Pi.sub_apply,sub_eq_zero] at hx
  rw [← hx,d.remaining,Continuation.capacity P (by exact_mod_cast d.lt) ht',d.coe_clock]

theorem change_cost (hc : Slack.Transition (capacityAt P.h - row H D) d.q)
    (ha : a ≤ b) (hb : b ≤ 1) :
    Canonical.value * ‖d.changeD D a b‖^2 = spent (tail P d.q) a b := by
  have he : Remaining.threshold (RegularCapacity.Positive.natural H) (endpoint H) *
      ‖(filtration H).predict (d.clock b) D - (filtration H).predict (d.clock a) D‖^2 =
      row H D (d.clock a) - row H D (d.clock b) := by
    rw [step_energy _ (NNReal.coe_le_coe.2 (d.increasing.monotone ha)),mul_sub]
    rfl
  rw [Canonical.same_value H,d.contact hc (ha.trans hb),d.contact hc hb,
    split_at _ (NNReal.coe_le_coe.2 ha) (by exact_mod_cast hb),mul_add,
    add_sub_cancel_right] at he
  rw [changeD,norm_smul,Real.norm_of_nonneg d.norm_pos.le,mul_pow,mul_left_comm,he,
    ← mul_assoc,d.scale,one_mul]

theorem local_bound (hc : Slack.Transition (capacityAt P.h - row H D) d.q)
    (ha : a ≤ b) (hb : b ≤ 1) :
    Canonical.value * (∫ z in Ioc a b ×ˢ (univ : Set Ω), d.v D z ^ 2 ∂d.ν) ≤
      spent (tail P d.q) a b :=
  (mul_le_mul_of_nonneg_left (d.energy D a b) Canonical.maximum.1.1.le).trans_eq
    (d.change_cost hc ha hb)

end RegularCapacity.Continuation.Anchor
end
