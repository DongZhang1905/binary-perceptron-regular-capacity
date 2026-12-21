import RegularCapacity.Splice.Correction

/-!
# Forecasting the spliced correction at and after the switch
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Splice

open MeasureTheory Filter Topology Set
open ProbabilityTheory Stochastic Continuation Smoothing Bridge Projection
open RegularCapacity.Positive (endpoint)
open scoped Real
variable {Ξ : Type*} [n : MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
variable {B : NNReal → Ξ → ℝ} (H : IsPreBrownianReal B ν)
variable {q s t : NNReal} {a : ℝ} {f U : ℝ → ℝ}
variable (h : Prefix.Data a q f U)
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable (w : Witness μ a q f U)

/-- Compare the optimal prediction with any predictor measurable by time t. -/
theorem compare {X Y : Lp ℝ 2 ν} (hy : AEStronglyMeasurable[past H t] Y ν) :
    ‖(filtration H).residual t X‖^2 ≤ ‖X-Y‖^2 := by
  have he := fixed H hy
  have hc : (filtration H).residual t (X-Y) = (filtration H).residual t X := by
    unfold Past.predict at he
    rw [Past.residual,Past.predict,map_sub,he,sub_sub_sub_cancel_right]
    rfl
  rw [← energy_decomp (filtration H) t (X-Y),hc]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem estimate (s : NNReal) :
    ‖(filtration H).residual ((anchor H h).clock s) (row H h w)‖^2 ≤
      (1-(q:ℝ)) * ‖Restart.final w - Restart.estimate w s‖^2 := by
  let Z := (Restart.atTime w s).lift (anchor H h) (start_law H h)
  have hZ : AEStronglyMeasurable[past H ((anchor H h).clock s)] Z ν :=
    (Restart.atTime w s).seen (anchor H h) (start_law H h)
  have hA := (start_seen H h).mono ((past H).mono ((anchor H h).after s))
  have hY : AEStronglyMeasurable[past H ((anchor H h).clock s)]
      (⇑(start H h + √(1-(q:ℝ)) • Z)) ν :=
    (hA.add (hZ.const_smul (√(1-(q:ℝ))))).congr
      ((Lp.coeFn_add _ _).trans (EventuallyEq.rfl.add (Lp.coeFn_smul _ Z))).symm
  refine (compare H (X := row H h w) hY).trans ?_
  have he : ‖future H h w-Z‖^2 = ‖Restart.final w - Restart.estimate w s‖^2 :=
    (Restart.output w).dist (anchor H h) (start_law H h) (Restart.atTime w s)
  rw [row,add_sub_add_left_eq_sub,← smul_sub,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow,Real.sq_sqrt (sub_nonneg.2 h.range.2.le),he]

variable {P : Columns.Path} (ha : 0 < a) (hp : Supply P w.columns a q U)
include ha hp

theorem later (hs : s ≤ 1) :
    a * ‖(filtration H).residual ((anchor H h).clock s) (row H h w)‖^2 ≤
      capacityAt P.h ((anchor H h).clock s) := by
  have hs' : (s:ℝ) ≤ 1 := by exact_mod_cast hs
  refine (mul_le_mul_of_nonneg_left (estimate H h w s) ha.le).trans ?_
  rw [(anchor H h).coe_clock,show (anchor H h).q = q from rfl,hp.after s ⟨s.coe_nonneg,hs'⟩,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (Restart.budget w ha.le hs) (sub_nonneg.2 h.range.2.le)

theorem at_split :
    a * ‖(filtration H).residual q (row H h w)‖^2 ≤ capacityAt P.h q := by
  have he := later H h w ha hp (show (0:NNReal) ≤ 1 by norm_num)
  rw [(anchor H h).clock_zero] at he
  exact he

end RegularCapacity.Splice
end
