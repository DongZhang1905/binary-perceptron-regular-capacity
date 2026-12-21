import RegularCapacity.Splice.Anchor

/-!
# A single terminal correction with the specified prediction at the split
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

def future (H : IsPreBrownianReal B ν) (h : Prefix.Data a q f U)
    (w : Witness μ a q f U) :=
  (Restart.output w).lift (anchor H h) (start_law H h)

def row (H : IsPreBrownianReal B ν) (h : Prefix.Data a q f U) (w : Witness μ a q f U) :=
  start H h + √(1-(q:ℝ)) • future H h w

theorem future_center : (filtration H).predict q (future H h w) = 0 := by
  apply Lp.ext
  exact (predict_eq H q _).trans ((Restart.full_center (anchor H h) (start_law H h) w).trans
    (Lp.coeFn_zero ℝ 2 ν).symm)

theorem split : (filtration H).predict q (row H h w) = start H h := by
  have he := fixed H (start_seen H h)
  have hz := future_center H h w
  unfold Past.predict at he hz
  rw [row,Past.predict,map_add,map_smul,he,hz,smul_zero,add_zero]

theorem represents : Smoothing.Represents H (row H h w) q U := by
  unfold Smoothing.Represents
  rw [split H h w]
  filter_upwards [start_eq H h,H.mk_ae_eq q] with ω hx he
  rw [hx,Function.comp_apply,show path H q ω = B q ω from he,shift,add_sub_cancel]

theorem fits : (anchor H h).Matches (row H h w) := by
  have hk : (anchor H h).k = (√(1-(q:ℝ)))⁻¹ := by
    rw [Anchor.k,(anchor H h).remaining]
    rfl
  filter_upwards [start_eq H h] with ω hx
  rw [hk]
  change U (path H q ω) / _ = _ * (path H q ω + (filtration H).predict q (row H h w) ω)
  rw [split H h w,hx,Function.comp_apply,shift,add_sub_cancel,div_eq_mul_inv,mul_comm]

theorem residual :
    (filtration H).residual q (row H h w) = √(1-(q:ℝ)) • future H h w := by
  rw [Past.residual,split H h w,row,add_sub_cancel_left]

theorem correction : (anchor H h).correction (row H h w) = future H h w := by
  have hs := Real.sqrt_pos.mpr (sub_pos.mpr h.range.2)
  have hk : (anchor H h).k = (√(1-(q:ℝ)))⁻¹ := by
    rw [Anchor.k,(anchor H h).remaining]
    rfl
  rw [Anchor.correction,hk]
  change _ • (filtration H).residual q (row H h w) = _
  rw [residual H h w,smul_smul,inv_mul_cancel₀ hs.ne',one_smul]

theorem terminal : ∀ᵐ ω ∂ν, 0 ≤ endpoint H ω + row H h w ω := by
  have he := (anchor H h).before_projection (fits H h w)
  rw [correction H h w] at he
  filter_upwards [he,Restart.nonneg (anchor H h) (start_law H h) w] with ω he' hh
  apply nonneg_of_mul_nonneg_right _ (anchor H h).norm_pos
  rw [← he']
  exact hh

end RegularCapacity.Splice
end
