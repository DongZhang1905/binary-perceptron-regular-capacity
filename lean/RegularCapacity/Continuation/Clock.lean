import RegularCapacity.Continuation.Column
import RegularCapacity.Stochastic.Block

/-!
# The rescaled Brownian motion and its independence from the initial margin
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Continuation

open MeasureTheory Filter Topology Set
open ProbabilityTheory Stochastic MathFin.ItoIntegralL2
open scoped InnerProductSpace Real
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}
variable {B : NNReal → Ω → ℝ} {H : IsPreBrownianReal B μ}
variable {s t a b : NNReal} {D : Lp ℝ 2 μ} {P : Columns.Path}

structure Anchor (H : IsPreBrownianReal B μ) where
  q : NNReal
  lt : q < 1
  Y : Ω → ℝ
  seen : Measurable[past H q] Y

namespace Anchor
variable (d : Anchor H)

def r := 1 - d.q

def k := (√(d.r : ℝ))⁻¹

def clock (u : NNReal) := d.q + d.r*u

theorem remaining : (d.r : ℝ) = 1 - d.q := by rw [r,NNReal.coe_sub d.lt.le,NNReal.coe_one]

theorem positive : 0 < d.r := tsub_pos_of_lt d.lt

theorem norm_pos : 0 < d.k := inv_pos.mpr (Real.sqrt_pos.mpr (NNReal.coe_pos.mpr d.positive))

theorem scale : d.k^2 * (d.r : ℝ) = 1 := by
  rw [k,inv_pow,Real.sq_sqrt d.r.coe_nonneg,inv_mul_cancel₀ (NNReal.coe_pos.mpr d.positive).ne']

theorem coe_clock (s : NNReal) : (d.clock s : ℝ) = time d.q s := by
  rw [clock,NNReal.coe_add,NNReal.coe_mul,d.remaining,time]

theorem clock_zero : d.clock 0 = d.q := by simp [clock]

theorem clock_one : d.clock 1 = 1 := by
  apply NNReal.eq
  rw [d.coe_clock,NNReal.coe_one,time_one]

theorem increasing : StrictMono d.clock := fun _ _ h =>
  add_lt_add_right (mul_lt_mul_of_pos_left h d.positive) _

theorem after (s : NNReal) : d.q ≤ d.clock s := by
  rw [← d.clock_zero]
  exact d.increasing.monotone (by positivity)

theorem within (ht : t ≤ 1) : d.clock t ≤ 1 := (d.increasing.monotone ht).trans d.clock_one.le

def W (u : NNReal) (ω : Ω) := d.k * (path H (d.clock u) ω - path H d.q ω)

theorem motion : IsPreBrownianReal d.W μ :=
  ((motionPath H).shift d.q).smul d.positive.ne'

theorem cont (ω : Ω) : Continuous fun u => d.W u ω :=
  continuous_const.mul (((H.continuous_mk ω).comp
    (continuous_const.add (continuous_const.mul continuous_id))).sub continuous_const)

theorem meas (u : NNReal) : Measurable (d.W u) :=
  measurable_const.mul ((H.measurable_mk _).sub (H.measurable_mk _))

theorem known (h : s ≤ t) : Measurable[past H t] (path H s) := Measurable.of_comap_le
  (le_iSup_of_le s (le_iSup_of_le h le_rfl))

theorem W_seen (t : NNReal) : Measurable[past H (d.clock t)] (d.W t) := by
  have hm : Measurable[past H (d.clock t)] (fun _ : Ω => d.k) := measurable_const
  exact hm.mul ((known (H := H) le_rfl).sub (known (H := H) (d.after t)))

theorem independent : IndepFun d.Y (fun ω u => d.W u ω) μ := by
  have hm : past H d.q ≤ MeasurableSpace.comap
      (fun ω (t : Iic d.q) => path H t ω) inferInstance := by
    apply iSup_le
    intro i
    apply iSup_le
    intro hi
    exact ((measurable_pi_apply (⟨i,hi⟩ : Iic d.q)).comp
      (Measurable.of_comap_le (f := fun ω (t : Iic d.q) => path H t ω) le_rfl)).comap_le
  have hi := ((motionPath H).indepFun_shift d.q).symm
  let f := fun ω (u : NNReal) => path H (d.q + u) ω - path H d.q ω
  have hh : IndepFun d.Y f μ :=
    indep_of_indep_of_le_left hi (d.seen.comap_le.trans hm)
  let g := fun (z : NNReal → ℝ) (u : NNReal) => d.k * z (d.r*u)
  have hg : Measurable g := Measurable.of_eval fun _ =>
    measurable_const.mul (measurable_pi_apply _)
  exact hh.comp measurable_id hg

end Anchor

end RegularCapacity.Continuation
end
