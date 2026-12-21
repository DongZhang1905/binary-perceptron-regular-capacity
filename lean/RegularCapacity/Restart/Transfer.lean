import RegularCapacity.Restart.History
import RegularCapacity.Restart.Center

/-!
# Transferring continuation rules between arbitrary probability spaces
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Restart

open MeasureTheory Filter Topology Set
open ProbabilityTheory Stochastic Continuation
open Canonical (law Paths)
variable {Ξ : Type*} [n : MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
variable {B : NNReal → Ξ → ℝ} {H : IsPreBrownianReal B ν}
variable (d : Anchor H)
open scoped Real
open Continuation (initialLaw)
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {a Q : ℝ} {f U : ℝ → ℝ} {s : NNReal}
variable (hd : MeasurePreserving d.Y ν (initialLaw Q U))
variable (w : Continuation.Witness μ a Q f U)

theorem law_eq (hd : MeasurePreserving d.Y ν (initialLaw Q U)) :
    MeasurePreserving (read d.Y d.W) ν (inputs Q U) :=
  joint_law hd d.motion d.meas d.independent

namespace Code
variable {w} {X : Lp ℝ 2 μ} (c : Code w s X)

def lift (hd : MeasurePreserving d.Y ν (initialLaw Q U)) (c : Code w s X) :=
  (c.mem.comp_measurePreserving (law_eq d hd)).toLp _

theorem lift_eq : ⇑(c.lift d hd) =ᵐ[ν] c.payoff ∘ read d.Y d.W :=
  (c.mem.comp_measurePreserving (law_eq d hd)).coeFn_toLp

theorem norm : ‖c.lift d hd‖^2 = ‖X‖^2 := by
  rw [← c.energy,← Polarization.pull (law_eq d hd) c.mem.integrable_sq.aestronglyMeasurable,
    MathFin.lp_two_norm_sq]
  exact integral_congr_ae ((c.lift_eq d hd).pow_const 2)

theorem dist {Y : Lp ℝ 2 μ} {t : NNReal} (b : Code w t Y) :
    ‖c.lift d hd-b.lift d hd‖^2 = ‖X-Y‖^2 := by
  have hi : MemLp (fun z => c.payoff z - b.payoff z) 2 (inputs Q U) := c.mem.sub b.mem
  rw [← c.distance b,← Polarization.pull (law_eq d hd) hi.integrable_sq.aestronglyMeasurable,
    MathFin.lp_two_norm_sq]
  exact integral_congr_ae (((Lp.coeFn_sub _ _).trans
    ((c.lift_eq d hd).sub (b.lift_eq d hd))).pow_const 2)

theorem seen : AEStronglyMeasurable[past H (d.clock s)] (c.lift d hd) ν := by
  have hm : Measurable[d.joint s] (stop s ∘ read d.Y d.W) :=
    available (d.Y_meas s) (fun t ht => (d.adapted t).mono (d.joint.mono ht) le_rfl)
  exact ((c.meas.comp hm).mono (d.smaller s) le_rfl).aestronglyMeasurable.congr (c.lift_eq d hd).symm

end Code

theorem full_center :
    ν[⇑((output w).lift d hd) | past H d.q] =ᵐ[ν] fun _ => (0:ℝ) := by
  have hx := (output w).lift_eq d hd
  have hi := ((Lp.memLp _).integrable (by norm_num : (1:ENNReal) ≤ 2)).congr hx
  exact (condExp_congr_ae hx).trans ((conditional d (output w).measurable hi).trans
    (hd.quasiMeasurePreserving.ae (mean_zero w)))

theorem nonneg : ∀ᵐ ω ∂ν, 0 ≤ d.Y ω + d.W 1 ω + (output w).lift d hd ω := by
  filter_upwards [(output w).lift_eq d hd,(law_eq d hd).quasiMeasurePreserving.ae
    (feasible w)] with ω he hh
  rw [he]
  exact hh

end RegularCapacity.Restart
end
