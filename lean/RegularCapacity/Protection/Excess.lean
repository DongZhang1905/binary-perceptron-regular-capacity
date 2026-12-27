import RegularCapacity.Positive.Deficit
import RegularCapacity.Protection.Parameters
import RegularCapacity.Positive.Feasible

/-!
# A Gaussian excess estimate uniform in the variance upper bound
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Protection

open MeasureTheory Filter Topology Set
open ProbabilityTheory Projection
open Real (exp log)
open scoped Real
variable {r u x z : ℝ}

theorem exp_bound (x : ℝ) : x ≤ 3/4 * exp (x/2) := by
  rcases le_or_gt x 0 with h|h
  · exact h.trans (by positivity)
  have he : x/2 ≤ exp (x/2-1) := by
    simpa only [sub_add_cancel] using Real.add_one_le_exp (x/2-1)
  have hm := (mul_le_mul_of_nonneg_right
    (show (8:ℝ)/3 ≤ exp 1 by linarith [Real.exp_one_gt_d9]) (Real.exp_pos (x/2-1)).le)
  rw [← Real.exp_add,add_sub_cancel] at hm
  linarith

theorem point (hr : 0 < r) (hu : 0 < u) (x : ℝ) :
    (max (r*u) (-x)-r*u)^2 ≤
      ((3*r/(4*u))^2 * exp (-(u^2))) * exp ((-u/r)*x) := by
  have he : max (r*u) (-x)-r*u ≤ 3*r/(4*u)*exp ((-(u^2)+(-u/r)*x)/2) := by
    rw [sub_le_iff_le_add]
    refine max_le (le_add_of_nonneg_left (by positivity)) ?_
    have h := mul_le_mul_of_nonneg_left (exp_bound (-(u^2)+(-u/r)*x))
      (show 0 ≤ r/u by positivity)
    rw [show r/u * (-(u^2)+(-u/r)*x) = -x-r*u by field_simp;ring,
      ← mul_assoc,show r/u * (3/4) = 3*r/(4*u) by ring] at h
    exact sub_le_iff_le_add.mp h
  refine (pow_le_pow_left₀ (sub_nonneg.mpr (le_max_left _ _)) he 2).trans_eq ?_
  rw [mul_pow,sq (exp _),← Real.exp_add,add_halves,Real.exp_add,mul_assoc]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ} {v : NNReal}

theorem moment (hx : HasLaw X (gaussianReal 0 v) μ) (hr : 0 < r) (hu : 0 < u)
    (hv : (v : ℝ) ≤ r^2) :
    (∫ ω, (max (r*u) (-X ω)-r*u)^2 ∂μ) ≤ (3*r/(4*u)*exp (-(u^2)/4))^2 := by
  let t := -u/r
  have he : (∫ ω, exp (t * X ω) ∂μ) = exp (0*t + (v:ℝ)*t^2/2) := mgf_gaussianReal hx t
  have hi : Integrable (fun ω => exp (t * X ω)) μ := by
    by_contra h
    rw [integral_undef h] at he
    exact (Real.exp_pos _).ne he
  have ht : (v:ℝ)*t^2/2 ≤ u^2/2 := by
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hv
      (sq_nonneg t)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    unfold t
    field_simp
  apply le_trans (integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
    (hi.const_mul ((3*r/(4*u))^2 * exp (-(u^2)))) (Eventually.of_forall fun _ => point hr hu _))
  rw [integral_const_mul,he,zero_mul,zero_add,mul_assoc,← Real.exp_add,mul_pow,
    sq (exp _),← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [ht])) (sq_nonneg _)

theorem excess (hx : HasLaw X (gaussianReal 0 v) μ) (hr : 0 < r) (hu : 0 < u)
    (hv : (v : ℝ) ≤ r^2) {V : Lp ℝ 2 μ}
    (he : ⇑V =ᵐ[μ] fun ω => max (r*u) (-X ω)-r*u) :
    ‖V‖ ≤ 3*r/(4*u)*exp (-(u^2)/4) := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 3*r/(4*u)*exp (-(u^2)/4))).mp
  rw [norm_sq]
  refine le_trans (le_of_eq (integral_congr_ae ?_)) (moment hx hr hu hv)
  exact he.pow_const 2

end RegularCapacity.Protection
end

/-!
# Protection on one interval without a continuous-time control
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Protection

open MeasureTheory Filter Topology Set
open ProbabilityTheory Projection
open Real (exp log)
open scoped Real
variable {r u x z : ℝ}
variable {k i j n : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : NNReal → Ω → ℝ} {F : Information Ω} {Z D : Lp ℝ 2 μ}

def time (x : ℝ) (k : ℕ) := (atTime x k).toNNReal

theorem time_eq (hx : 16 ≤ x) (k : ℕ) : (time x k : ℝ) = atTime x k :=
  Real.coe_toNNReal _ (time_range hx k).1

theorem distance (hx : 16 ≤ x) (k : ℕ) :
    (nndist (time x (k+1) : ℝ) (time x k : ℝ) : ℝ) ≤ width x k ^ 2 := by
  rw [coe_nndist,Real.dist_eq,time_eq hx,time_eq hx,
    abs_of_nonneg (sub_nonneg.mpr (later x (Nat.le_succ k))),← time_left x k]
  gcongr;exact (time_range hx (k+1)).2

theorem last_distance (hx : 16 ≤ x) (k : ℕ) :
    (nndist ((1:NNReal) : ℝ) (time x k : ℝ) : ℝ) = width x k ^ 2 := by
  rw [coe_nndist,Real.dist_eq,time_eq hx,NNReal.coe_one,
    abs_of_nonneg (sub_nonneg.mpr (time_range hx k).2),time_left]

def increment (B : NNReal → Ω → ℝ) (x : ℝ) (k : ℕ) := B (time x (k+1)) - B (time x k)
def pay (B : NNReal → Ω → ℝ) (x : ℝ) (k : ℕ) (ω : Ω) := max (level x k) (-increment B x k ω)

variable (H : IsPreBrownianReal B μ)

include H in
theorem pay_sq (x : ℝ) (k : ℕ) : MemLp (pay B x k) 2 μ :=
  (memLp_const (level x k)).sup
    (((H.hasLaw_sub (time x (k+1)) (time x k)).hasGaussianLaw.memLp (by norm_num)).neg)

def step (x : ℝ) (k : ℕ) := (pay_sq H x k).toLp _

theorem step_ae (x : ℝ) (k : ℕ) : ⇑(step H x k) =ᵐ[μ] pay B x k :=
  MemLp.coeFn_toLp _

theorem step_excess (hx : 16 ≤ x) (k : ℕ) :
    ‖step H x k-Lp.const 2 μ (level x k)‖ + extra x (k+1) ≤ extra x k := by
  refine le_trans (add_le_add_left (excess (H.hasLaw_sub (time x (k+1)) (time x k))
    (width_pos x k) (cutoff_pos hx k) (distance hx k) ?_) _) (loss hx k)
  filter_upwards [step_ae H x k,Lp.coeFn_const 2 μ (level x k),
    Lp.coeFn_sub (step H x k) (Lp.const 2 μ (level x k))] with ω he hc hs
  rw [hs,Pi.sub_apply,he,hc];rfl

theorem step_total (hx : 16 ≤ x) (k : ℕ) : ‖step H x k‖ + slack x (k+1) ≤ slack x k := by
  have hp : 0 < level x k := mul_pos (width_pos x k) (cutoff_pos hx k)
  have hc : ‖Lp.const 2 μ (level x k)‖ = level x k := by
    rw [Lp.norm_const _ _ _ (by norm_num),Real.norm_eq_abs,abs_of_pos hp]
    simp [Measure.real]
  have ht := norm_le_norm_sub_add (step H x k) (Lp.const 2 μ (level x k))
  rw [hc] at ht
  rw [slack,slack,bulk_step x k]
  linarith only [ht,step_excess H hx k]

theorem predicted (hf : Positive.Reveals μ F B) (hx : 16 ≤ x) (k : ℕ)
    (hr : atTime x (k+1) ≤ r) : (F.past μ).residual r (step H x k) = 0 := by
  have hk (i : ℕ) (hi : i ≤ k+1) := hf r (time x i)
    (by rw [time_eq hx];exact (later x hi).trans hr)
  have hi := (hk (k+1) le_rfl).sub (hk k (Nat.le_succ _))
  have hp : AEStronglyMeasurable[F.sigma r] (pay B x k) μ := by
    obtain ⟨g,hg,he⟩ := hi
    let _ : MeasurableSpace Ω := F.sigma r
    refine ⟨_,(stronglyMeasurable_const (b := level x k)).sup hg.neg,?_⟩
    filter_upwards [he] with ω hω
    exact congrArg (fun z : ℝ => max (level x k) (-z)) hω
  have hm : step H x k ∈ (F.past μ).space r :=
    mem_lpMeas_iff_aestronglyMeasurable.mpr (hp.congr (step_ae H x k).symm)
  rw [Past.residual,Past.predict,Submodule.starProjection_eq_self_iff.mpr hm,sub_self]

theorem step_residual (F : Information Ω) (hx : 16 ≤ x) (k : ℕ) (r : ℝ) :
    ‖(F.past μ).residual r (step H x k)‖ + extra x (k+1) ≤ extra x k := by
  apply le_trans _ (step_excess H hx k)
  apply add_le_add_left
  apply Positive.best
  exact mem_lpMeas_iff_aestronglyMeasurable.mpr
    (aestronglyMeasurable_const.congr (Lp.coeFn_const 2 μ (level x k)).symm)

end RegularCapacity.Protection
end
