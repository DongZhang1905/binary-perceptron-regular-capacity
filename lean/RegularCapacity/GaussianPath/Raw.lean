import RegularCapacity.GaussianPath.Integration
import RegularCapacity.Step.Four

/-!
# Unnormalized design coordinates and their moments
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open ProbabilityTheory Obstruction Matrix Spectral
open scoped Real
universe u
variable (e : Experiment.{u}) {s t : ℝ}
open Step
variable (j : Fin e.cols)
variable (p : Index e)

def raw (t : ℝ) (w : Sample e) := rawCoord e p (Y e t w)

theorem raw_diff (s t : ℝ) : raw e p t - raw e p s = dW e s t p := by
  funext w
  simp [raw,dW,diff,rawCoord,mul_sub]

theorem raw_known (s : ℝ) : StronglyMeasurable[info e s] (raw e p s) := by
  have hy : Measurable[info e s] (Y e s) :=
    (read_meas e s).comp (Measurable.of_comap_le le_rfl : Measurable[info e s] (past e s))
  exact ((coord_cont e p).measurable.comp hy).stronglyMeasurable

theorem raw_law (s : ℝ) : HasLaw (raw e p s) (gaussianReal 0 s.toNNReal) (law e) := by
  refine (((Motion.process Canonical.observations).hasLaw_eval s.toNNReal).comp
    (measurePreserving_eval (fun _ : Index e => Canonical.law) p).hasLaw).congr ?_
  refine .of_forall fun w => ?_
  change √e.n * ((√e.n)⁻¹ * Motion.X Canonical.observations s (w p)) = _
  rw [mul_inv_cancel_left₀ (Real.sqrt_pos.mpr e.n_pos).ne']
  rfl

theorem raw_fourth (hs : 0 ≤ s) (hu : s ≤ 1) :
    (∫ w, raw e p s w ^ 4 ∂law e) ≤ normalFourth := by
  rw [normal_fourth hs (raw_law e p s)]
  exact mul_le_of_le_one_left normalFourth_nonneg
    ((pow_le_pow_left₀ hs hu 2).trans (by norm_num))

theorem raw_l4 (s : ℝ) : MemLp (raw e p s) 4 (law e) :=
  (raw_law e p s).hasGaussianLaw.memLp (by norm_num)

theorem raw_l2 (s : ℝ) : MemLp (raw e p s) 2 (law e) :=
  (raw_law e p s).hasGaussianLaw.memLp_two

theorem dW_l4 (hs : 0 ≤ s) (ht : s ≤ t) : MemLp (dW e s t p) 4 (law e) :=
  (dW_law e hs ht p).hasGaussianLaw.memLp (by norm_num)

theorem X_top (s : ℝ) : MemLp (X e j s) ⊤ (law e) :=
  MemLp.of_bound (X_l2 e j s).aestronglyMeasurable 1 (Eventually.of_forall fun w => bounded e s w j)

theorem err_l4 (hs : 0 ≤ s) (ht : s ≤ t) (hu : s < 1) :
    MemLp (err e j s t) 4 (law e) := by
  have hv (i : Index e) (_ : i ∈ Finset.univ) : MemLp (U e j s i * dW e s t i) 4 (law e) :=
    ((frozen e j hs ht hu).top i).mul (dW_l4 e i hs ht)
  exact (((X_top e j t).sub (X_top e j s)).mono_exponent le_top).sub
    (memLp_finsetSum' _ hv)

end RegularCapacity.GaussianPath
end

/-!
# Conditional second moments and the drift of a coordinate product
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open ProbabilityTheory Obstruction Matrix Spectral
open scoped Real
universe u
variable (e : Experiment.{u}) {s t : ℝ}
open Step
variable (j : Fin e.cols)
variable (p : Index e)

theorem current_response (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1) :
    (law e)[dW e s t p * X e j t | info e s] =ᵐ[law e] (t-s) • U e j s p :=
  (past_factor (info_mono e ht) (info_le e t) (dW_known e ht p).stronglyMeasurable
    ((X_l2 e j 1).integrable one_le_two) ((dW_l2 e hs ht p).integrable_mul (X_l2 e j 1))
    (conditional e ⟨hs.trans ht,hr⟩ j)).trans (partial_response e hs ht hr j p)

theorem cross_response (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1) :
    (law e)[dW e s t p * (X e j t-X e j s) | info e s] =ᵐ[law e] (t-s) • U e j s p := by
  rw [mul_sub]
  have hi := dW_l2 e hs ht p
  refine (condExp_sub (hi.integrable_mul (X_l2 e j t))
    (hi.integrable_mul (X_l2 e j s)) (info e s)).trans ?_
  have hz : (law e)[dW e s t p * X e j s | info e s] =ᵐ[law e] 0 := by
    rw [mul_comm]
    exact times_zero (adapted e s j).stronglyMeasurable (hi.integrable one_le_two)
      ((X_l2 e j s).integrable_mul hi) (dW_zero e hs ht p)
  filter_upwards [current_response e j p hs ht hr,hz] with w hw hv
  simp [hw,hv]

theorem projection (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1) (hu : s < 1) :
    (law e)[err e j s t * err e j s t | info e s] ≤ᵐ[law e]
      (law e)[X e j t * X e j t | info e s] - X e j s * X e j s :=
  (frozen e j hs ht hu).projection (X_l2 e j s) (X_l2 e j t)
    (adapted e s j).stronglyMeasurable (dW_pair e hs ht) (fun i => current_response e j i hs ht hr)
    (tower e ⟨hs,hu.le⟩ ⟨hs.trans ht,hr⟩ ht j)

end RegularCapacity.GaussianPath
end

/-!
# Uniform conditional variance, including a nonsmooth final observation
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open ProbabilityTheory Obstruction Matrix Spectral
open scoped Real
universe u
variable (e : Experiment.{u}) {s t : ℝ}
open Step
variable (j : Fin e.cols)

theorem mix_gradient (hr : t < 1) (r : ℝ) (A : e.Mat) :
    (∑ i, mix e (sq e (grad e t j i)) r A) ≤ e.L^2 := by
  have hi (i : Index e) (_ : i ∈ Finset.univ) :
      Integrable (fun z => sq e (grad e t j i) (step e A r z)) (Tensor.gaussian (Index e)) := by
    have h : MemLp (grad e t j i ∘ step e A r) 2 (Tensor.gaussian (Index e)) :=
      MemLp.of_bound ((grad_meas e t j i).comp (step_cont e A r).measurable).aestronglyMeasurable
        e.L (.of_forall fun _ => grad_bound e hr j i _)
    exact h.integrable_sq
  unfold mix
  rw [← integral_finsetSum _ hi]
  refine (integral_mono (integrable_finsetSum _ hi) (integrable_const (e.L^2)) ?_).trans (by simp)
  intro z
  have h := jacobian_bound e.n_pos e.nonneg ((continuous_const_smul _).measurable.comp
    (obs_meas e 1)) e.lip (at_matrix e hr (step e A r z)) (Pi.single j 1)
  rw [mulVec_single_one,energy_single,mul_one] at h
  exact h

theorem mix_moment (r : ℝ) (A : e.Mat) (k : ℕ) :
    Continuous (fun v => mix e (fun B => row e v j B ^ k) r A) := by
  unfold mix
  apply continuous_of_dominated (bound := fun _ => 1)
  · exact fun v => (((row_meas e v j).comp (step_cont e A r).measurable).pow_const _).aestronglyMeasurable
  · exact fun v => .of_forall fun z => by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (row_bound e _ _ _)
  · exact integrable_const _
  · exact .of_forall fun z =>
      ((cont_value e j).comp (continuous_id.prodMk (continuous_const (y := step e A r z)))).pow k

theorem mix_bound (hr : t ≤ 1) (r : ℝ) (A : e.Mat) :
    mix e (sq e (row e t j)) r A - mix e (row e t j) r A ^ 2 ≤ r^2 * e.L^2 := by
  have he (u : ℝ) (hu : u < 1) : mix e (sq e (row e u j)) r A - mix e (row e u j) r A ^ 2 ≤
      r^2 * e.L^2 :=
    (increment_energy e hu j A r).trans
      (mul_le_mul_of_nonneg_left (mix_gradient e j hu r A) (sq_nonneg _))
  rcases hr.eq_or_lt with h|h
  · subst t
    have hc := mix_moment e j r A 1
    simp only [pow_one] at hc
    apply le_of_tendsto (((mix_moment e j r A 2).sub
      (hc.pow 2)).continuousWithinAt (x := 1) (s := Iio 1))
    filter_upwards [self_mem_nhdsWithin] with v hv
    exact he _ hv
  exact he t h

end RegularCapacity.GaussianPath
end

/-!
# Mean square error after conditioning on all left endpoint data
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open ProbabilityTheory Obstruction Matrix Spectral
open scoped Real
universe u
variable (e : Experiment.{u}) {s t : ℝ}
open Step
variable (j : Fin e.cols)

theorem cond_gain (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1) :
    (law e)[X e j t * X e j t | info e s] - X e j s * X e j s ≤ᵐ[law e]
      fun _ => (t-s)*e.L^2 := by
  have he : (fun w => mix e (row e t j) √(t-s) (Y e s w)) =ᵐ[law e] X e j s :=
    (advance e hs ht (row_meas e t j) ((X_l2 e j t).integrable one_le_two)).symm.trans
      (tower e ⟨hs,ht.trans hr⟩ ⟨hs.trans ht,hr⟩ ht j)
  have hl := advance e (f := sq e (row e t j)) hs ht
    ((row_meas e t j).pow_const _) (X_l2 e j t).integrable_sq
  have hi : X e j t * X e j t = sq e (row e t j) ∘ Y e t := by
    funext w
    simp only [sq,Function.comp_apply,pow_two]
    rfl
  rw [hi]
  filter_upwards [he,hl] with w hw hv
  rw [Pi.sub_apply,Pi.mul_apply,hv,← pow_two,← hw]
  have hd := mix_bound e j hr √(t-s) (Y e s w)
  rw [Real.sq_sqrt (sub_nonneg.2 ht)] at hd
  exact hd

theorem cond_error (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1) (hu : s < 1) :
    (law e)[err e j s t * err e j s t | info e s] ≤ᵐ[law e] fun _ => (t-s)*e.L^2 :=
  (projection e j hs ht hr hu).trans (cond_gain e j hs ht hr)

end RegularCapacity.GaussianPath
end
