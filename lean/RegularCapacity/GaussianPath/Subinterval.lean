import RegularCapacity.Regression.Intervals
import RegularCapacity.GaussianPath.Response
import RegularCapacity.GaussianPath.Progressive

/-!
# Bridge innovations independent of all observations and the final matrix
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open ProbabilityTheory Obstruction Matrix Spectral
open scoped Real
universe u
variable (e : Experiment.{u}) {s t : ℝ}
open Regression
open Canonical (observations)
variable {p : Index e} {j : Fin e.cols}

def exterior (s : ℝ) (w : Sample e) := (past e s w,Y e 1 w)
def innovation (s t : ℝ) (p : Index e) (w : Sample e) := noise observations s t (w p)

theorem exterior_meas (s : ℝ) : Measurable (exterior e s) :=
  (past_meas e s).prodMk (obs_meas e 1)

theorem innovation_meas (s t : ℝ) (p : Index e) : Measurable (innovation e s t p) :=
  (noise_meas observations s t).comp (measurable_pi_apply p)

theorem exterior_indep (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1) (p : Index e) :
    IndepFun (exterior e s) (innovation e s t p) (law e) := by
  let Z := Index e → (Iic s.toNNReal → ℝ) × ℝ
  let f : Z → History e s × e.Mat :=
    fun z => (fun i => (z i).1, Motion.pack e.n (fun i => (z i).2))
  have hm : Measurable f := by
    have hg : Measurable (fun z : Z => fun i => (z i).2) :=
      Measurable.of_eval fun i => (measurable_pi_apply i).snd
    exact (Measurable.of_eval fun i => (measurable_pi_apply i).fst).prodMk
      ((Motion.pack_cont e.n).measurable.comp hg)
  exact (Motion.collect_indep (Index e) (observe_meas observations s)
    (noise_meas observations s t) (bridge observations hs ht hr)).comp hm (measurable_pi_apply p)

theorem innovation_int (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1) (p : Index e) :
    Integrable (innovation e s t p) (law e) := by
  have hi : Integrable (noise observations s t) Canonical.law :=
    ((inc_int observations hs ht).const_mul (1-t)).sub
      ((inc_int observations (hs.trans ht) hr).const_mul (t-s))
  exact (measurePreserving_eval (fun _ : Index e => Canonical.law) p).hasLaw.integrable_comp hi

theorem innovation_center (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1) (p : Index e) :
    ∫ w, innovation e s t p w ∂law e = 0 :=
  ((measurePreserving_eval (fun _ : Index e => Canonical.law) p).hasLaw.integral_comp
    (noise_meas observations s t).aestronglyMeasurable).trans (noise_center observations hs ht hr)

theorem raw_inc (p : Index e) (s t : ℝ) (w : Sample e) :
    rawCoord e p (diff e s t w) = inc observations s t (w p) := by
  change √e.n * ((√e.n)⁻¹ * Motion.X observations t (w p) -
    (√e.n)⁻¹ * Motion.X observations s (w p)) = _
  rw [← mul_sub,mul_inv_cancel_left₀ (Real.sqrt_pos.2 e.n_pos).ne']
  rfl

theorem innovation_eq (s t : ℝ) (p : Index e) (w : Sample e) :
    innovation e s t p w =
    (1-s) * rawCoord e p (diff e s t w) - (t-s) * rawCoord e p (diff e s 1 w) := by
  simp only [innovation,Regression.noise,raw_inc,inc]
  ring

end RegularCapacity.GaussianPath
end

/-!
# The terminal response on every subinterval
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open ProbabilityTheory Obstruction Matrix Spectral
open scoped Real
universe u
variable (e : Experiment.{u}) {s t : ℝ}
open Regression
open Canonical (observations)
variable {p : Index e} {j : Fin e.cols}

abbrev outside (s : ℝ) := MeasurableSpace.comap (exterior e s) inferInstance

theorem info_outside (s : ℝ) : info e s ≤ outside e s := by
  have hm : Measurable[outside e s] (exterior e s) := Measurable.of_comap_le le_rfl
  exact hm.fst.comap_le

theorem terminal_known (s : ℝ) (j : Fin e.cols) :
    Measurable[outside e s] (fun w => output e 1 w j) := by
  have hm : Measurable[outside e s] (exterior e s) := Measurable.of_comap_le le_rfl
  have h := (continuous_output (clip_lipschitz e.lip) j).measurable.comp hm.snd
  simp only [terminal]
  exact h

theorem centered (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1) (j : Fin e.cols) (p : Index e) :
    (law e)[innovation e s t p * (fun w => output e 1 w j) | info e s] =ᵐ[law e] 0 := by
  have hi := innovation_int e hs ht hr p
  exact center (exterior_meas e s) (innovation_meas e s t p)
    (exterior_indep e hs ht hr p) hi (info_outside e s)
    (innovation_center e hs ht hr p) (terminal_known e s j)
    (hi.mul_bdd ((adapted e 1 j).mono (info_le e 1) le_rfl).aestronglyMeasurable
      (Eventually.of_forall fun w => bounded e 1 w j))

def partialMoment (s t : ℝ) (j : Fin e.cols) (p : Index e) (w : Sample e) :=
  rawCoord e p (diff e s t w) * output e 1 w j

theorem partial_int (hs : 0 ≤ s) (ht : s ≤ t) (j : Fin e.cols) (p : Index e) :
    Integrable (partialMoment e s t j p) (law e) :=
  (coord_int e p hs ht).mul_bdd
    ((adapted e 1 j).mono (info_le e 1) le_rfl).aestronglyMeasurable
    (Eventually.of_forall fun w => bounded e 1 w j)

theorem partial_response (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1)
    (j : Fin e.cols) (p : Index e) :
    (law e)[partialMoment e s t j p | info e s] =ᵐ[law e] fun w => (t-s) * V e w s j p := by
  rcases (ht.trans hr).eq_or_lt with h|h
  · have he : s = t := le_antisymm ht (hr.trans h.ge)
    subst t
    have hz : partialMoment e s s j p = 0 := by
      ext w
      simp [partialMoment,raw_inc,inc]
    simp [hz]
    exact EventuallyEq.rfl
  have he : innovation e s t p * (fun w => output e 1 w j) =
      (1-s) • partialMoment e s t j p - (t-s) • moment e s j p := by
    funext w
    simp only [Pi.mul_apply,innovation_eq,Pi.sub_apply,Pi.smul_apply,
      smul_eq_mul,partialMoment,moment]
    ring
  have hc := centered e hs ht hr j p
  rw [he] at hc
  have hl := linear_zero (partial_int e hs ht j p) (moment_int e ⟨hs,h.le⟩ j p) hc
  filter_upwards [hl,response e ⟨hs,h⟩ j p] with w hw hv
  apply mul_left_cancel₀ (sub_pos.2 h).ne'
  rw [hw,hv,mul_left_comm]

end RegularCapacity.GaussianPath
end

/-!
# The Gaussian slope itself is a martingale before the singular endpoint
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open ProbabilityTheory Obstruction Matrix Spectral
open scoped Real
universe u
variable (e : Experiment.{u}) {s t : ℝ}
open Regression
open Canonical (observations)
variable {p : Index e} {j : Fin e.cols}

theorem moment_tower (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1)
    (j : Fin e.cols) (p : Index e) :
    (law e)[moment e t j p | info e s] =ᵐ[law e] fun w => (1-t) * V e w s j p := by
  have h := partial_response e hs (ht.trans hr) le_rfl j p
  have h' := partial_response e hs ht hr j p
  have he : moment e t j p = partialMoment e s 1 j p - partialMoment e s t j p := by
    funext w
    simp only [moment,partialMoment,Pi.sub_apply,raw_inc,inc]
    ring
  rw [he]
  refine (condExp_sub (partial_int e hs (ht.trans hr) j p)
    (partial_int e hs ht j p) _).trans ?_
  filter_upwards [h,h'] with w hw hw'
  rw [Pi.sub_apply,hw,hw']
  ring

theorem slope_tower (hs : 0 ≤ s) (ht : s ≤ t) (hr : t < 1)
    (j : Fin e.cols) (p : Index e) :
    (law e)[fun w => V e w t j p | info e s] =ᵐ[law e] fun w => V e w s j p := by
  let f := fun w => V e w t j p
  have h : (law e)[(1-t) • f | info e s] =ᵐ[law e] fun w => (1-t) * V e w s j p :=
    (condExp_congr_ae (response e ⟨hs.trans ht,hr⟩ j p).symm).trans
      ((condExp_condExp_of_le (info_mono e ht) (info_le e t)).trans
        (moment_tower e hs ht hr.le j p))
  filter_upwards [h,condExp_smul (μ := law e) (1-t) f (info e s)] with w hw hv
  rw [hv] at hw
  exact mul_left_cancel₀ (sub_pos.2 hr).ne' hw

theorem slope_adapted (hs : s ∈ Icc (0:ℝ) 1) (j : Fin e.cols) (p : Index e) :
    StronglyMeasurable[info e s] (fun w => V e w s j p) :=
  (progressive e j p).stronglyAdapted ⟨s,hs⟩

def before : Filtration (Ico (0:ℝ) 1) (inferInstance : MeasurableSpace (Sample e)) :=
  ⟨fun t => info e t.val,fun _ _ h => info_mono e h,fun t => info_le e t.val⟩

theorem slope_martingale (j : Fin e.cols) (p : Index e) :
    Martingale (fun t : Ico (0:ℝ) 1 => fun w => V e w t.val j p) (before e) (law e) :=
  ⟨fun t => slope_adapted e ⟨t.property.1,t.property.2.le⟩ j p,
    fun t r ht => slope_tower e t.property.1 ht r.property.2 j p⟩

theorem slope_control (hs : s < 1) (w : Sample e) : Bound (V e w s)ᵀ (e.L^2) :=
  jacobian_bound e.n_pos e.nonneg ((continuous_const_smul _).measurable.comp
    (obs_meas e 1)) e.lip (jacobian e w hs)

theorem slope_bound (hs : s < 1) (w : Sample e) (j : Fin e.cols) (p : Index e) :
    ‖V e w s j p‖ ≤ e.L := by
  rw [Real.norm_eq_abs]
  have h := (slope_control e hs w).entry p j
  rw [Real.sqrt_sq e.nonneg] at h
  exact h

end RegularCapacity.GaussianPath
end

/-!
# Conditional moments of the raw array noise
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open ProbabilityTheory Obstruction Matrix Spectral
open scoped Real
universe u
variable (e : Experiment.{u}) {s t : ℝ}
open Regression
open Canonical (observations)
variable {p : Index e} {j : Fin e.cols}

def dW (s t : ℝ) (p : Index e) (w : Sample e) := rawCoord e p (diff e s t w)

theorem dW_law (hs : 0 ≤ s) (ht : s ≤ t) (p : Index e) :
    HasLaw (dW e s t p) (gaussianReal 0 (t-s).toNNReal) (law e) := by
  refine ((Motion.inc_law observations hs ht).comp
    (measurePreserving_eval (fun _ : Index e => Canonical.law) p).hasLaw).congr ?_
  exact Eventually.of_forall fun w => raw_inc e p s t w

theorem dW_l2 (hs : 0 ≤ s) (ht : s ≤ t) (p : Index e) : MemLp (dW e s t p) 2 (law e) :=
  (dW_law e hs ht p).hasGaussianLaw.memLp_two

theorem dW_mean (hs : 0 ≤ s) (ht : s ≤ t) (p : Index e) :
    ∫ w, dW e s t p w ∂law e = 0 :=
  (dW_law e hs ht p).integral_eq.trans integral_id_gaussianReal

theorem dW_known (ht : s ≤ t) (p : Index e) : Measurable[info e t] (dW e s t p) := by
  have hy (r : ℝ) : Measurable[info e r] (Y e r) :=
    (read_meas e r).comp (Measurable.of_comap_le le_rfl : Measurable[info e r] (past e r))
  have hd : Measurable[info e t] (diff e s t) := by
    let := countable_topology e
    exact (continuous_fst.sub continuous_snd : Continuous (fun z : e.Mat × e.Mat =>
      z.1 - z.2)).measurable.comp ((hy t).prodMk ((hy s).mono (info_mono e ht) le_rfl))
  exact (coord_cont e p).measurable.comp hd

theorem dW_cross (hs : 0 ≤ s) (ht : s ≤ t) (p q : Index e) :
    (∫ w, (dW e s t p * dW e s t q) w ∂law e) = if p = q then t-s else 0 := by
  split
  next h =>
    subst q
    have h := dW_law e hs ht p
    have hi := h.variance_eq.trans (variance_id_gaussianReal.trans
      (Real.coe_toNNReal _ (sub_nonneg.2 ht)))
    rw [variance_eq_integral h.aemeasurable,dW_mean e hs ht p] at hi
    simpa only [sub_zero,Pi.mul_apply,sq] using hi
  next h =>
    have hind : iIndepFun (dW e s t) (law e) := by
      unfold dW
      simp only [raw_inc]
      exact iIndepFun_pi (μ := fun _ : Index e => Canonical.law)
        (X := fun _ => inc observations s t) (fun _ => (inc_meas observations s t).aemeasurable)
    rw [(hind.indepFun h).integral_mul_eq_mul_integral (dW_l2 e hs ht p).aestronglyMeasurable
      (dW_l2 e hs ht q).aestronglyMeasurable,dW_mean e hs ht p,zero_mul]

theorem diff_predict (ht : s ≤ t) {f : e.Mat → ℝ} (hf : Measurable f) :
    (law e)[f ∘ diff e s t | info e s] =ᵐ[law e] fun _ => ∫ w, f (diff e s t w) ∂law e := by
  have hi : IndepFun (f ∘ diff e s t) (past e s) (law e) :=
    (independent e ht).symm.comp hf measurable_id
  have hm : Measurable[MeasurableSpace.comap (f ∘ diff e s t) inferInstance] (f ∘ diff e s t) :=
    Measurable.of_comap_le le_rfl
  exact condExp_indep_eq (μ := law e) (hf.comp (diff_meas e s t)).comap_le
    (info_le e s) hm.stronglyMeasurable hi

theorem dW_zero (hs : 0 ≤ s) (ht : s ≤ t) (p : Index e) :
    (law e)[dW e s t p | info e s] =ᵐ[law e] 0 :=
  (diff_predict e ht (coord_cont e p).measurable).trans
    (.of_forall fun _ => dW_mean e hs ht p)

theorem dW_pair (hs : 0 ≤ s) (ht : s ≤ t) (p q : Index e) :
    (law e)[dW e s t p * dW e s t q | info e s] =ᵐ[law e]
      fun _ => if p = q then t-s else 0 :=
  (diff_predict e ht ((coord_cont e p).mul (coord_cont e q)).measurable).trans
    (.of_forall fun _ => dW_cross e hs ht p q)

end RegularCapacity.GaussianPath
end
