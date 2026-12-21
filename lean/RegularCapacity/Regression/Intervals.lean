import RegularCapacity.Bridge.Product
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import RegularCapacity.Motion.Scalar
import Mathlib.Probability.ConditionalExpectation

/-!
# Regrouping three independent observations for a Gaussian bridge
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Regression

open MeasureTheory Filter Topology Set
open ProbabilityTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem regroup {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    {X : Ω → A} {Y : Ω → B} {Z : Ω → C} (hx : Measurable X) (hy : Measurable Y)
    (hz : Measurable Z) (h : IndepFun X (fun w => (Y w,Z w)) μ) (hi : IndepFun Y Z μ) :
    IndepFun (fun w => (X w,Y w)) Z μ := by
  have hi' : IndepFun X Y μ := h.comp measurable_id measurable_fst
  rw [indepFun_iff_map_prod_eq_prod_map_map (hx.prodMk hy).aemeasurable hz.aemeasurable]
  apply MeasurableEquiv.prodAssoc.map_measurableEquiv_injective
  rw [Measure.map_map MeasurableEquiv.prodAssoc.measurable ((hx.prodMk hy).prodMk hz),
    hi'.map_prod_eq_prod_map_map hx.aemeasurable hy.aemeasurable,Measure.prodAssoc_prod]
  change μ.map (fun w => (X w,Y w,Z w)) = _
  rw [h.map_prod_eq_prod_map_map hx.aemeasurable (hy.prodMk hz).aemeasurable,
    hi.map_prod_eq_prod_map_map hy.aemeasurable hz.aemeasurable]

theorem normal_pair {X Y : Ω → ℝ} {a b : ℝ} (hx : HasGaussianLaw X μ)
    (hy : HasGaussianLaw Y μ) (hxy : IndepFun X Y μ)
    (ha : Var[X; μ] = a) (hb : Var[Y; μ] = b) :
    IndepFun (X+Y) ((fun w => b * X w) - (fun w => a * Y w)) μ := by
  let L := ContinuousLinearMap.fst ℝ ℝ ℝ
  let R := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hg : HasGaussianLaw (fun w => (b * X w - a * Y w,X w + Y w)) μ :=
    (hxy.hasGaussianLaw hx hy).map ((b • L - a • R).prod (L+R))
  have hX := hx.memLp_two
  have hY := hy.memLp_two
  apply IndepFun.symm
  apply HasGaussianLaw.indepFun_of_covariance_eq_zero hg
  change covariance ((fun w => b * X w) - (fun w => a * Y w)) (X+Y) μ = 0
  rw [covariance_sub_left (hX.const_mul b) (hY.const_mul a) (hX.add hY),
    covariance_const_mul_left,covariance_const_mul_left,
    covariance_add_right hX hX hY,covariance_add_right hY hX hY,
    hxy.covariance_eq_zero hX hY,hxy.symm.covariance_eq_zero hY hX,
    covariance_self hX.aemeasurable,covariance_self hY.aemeasurable,ha,hb]
  ring

end RegularCapacity.Regression
end

/-!
# A centered scalar bridge independent of the entire past and terminal value
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Regression

open MeasureTheory Filter Topology Set
open ProbabilityTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {B : NNReal → Ω → ℝ} (H : IsPreBrownianReal B μ) {s t : ℝ}

def earlier (s : ℝ) (z : Ω) (u : Iic s.toNNReal) := IsPreBrownianReal.mk B H u.val z
def inc (s t : ℝ) (z : Ω) := Motion.X H t z - Motion.X H s z
def noise (s t : ℝ) (z : Ω) := (1-t) * inc H s t z - (t-s) * inc H t 1 z
def observe (s : ℝ) (z : Ω) := (earlier H s z,Motion.X H 1 z)

theorem earlier_meas (s : ℝ) : Measurable (earlier H s) :=
  Measurable.of_eval fun u : Iic s.toNNReal => H.measurable_mk u.val

theorem inc_meas (s t : ℝ) : Measurable (inc H s t) :=
  (Motion.measurable H t).sub (Motion.measurable H s)

theorem noise_meas (s t : ℝ) : Measurable (noise H s t) :=
  (measurable_const.mul (inc_meas H s t)).sub (measurable_const.mul (inc_meas H t 1))

theorem observe_meas (s : ℝ) : Measurable (observe H s) :=
  (earlier_meas H s).prodMk (Motion.measurable H 1)

theorem inc_center (hs : 0 ≤ s) (ht : s ≤ t) : ∫ z, inc H s t z ∂μ = 0 :=
  (Motion.inc_law H hs ht).integral_eq.trans integral_id_gaussianReal

theorem inc_var (hs : 0 ≤ s) (ht : s ≤ t) : Var[inc H s t; μ] = t - s := by
  refine (Motion.inc_law H hs ht).variance_eq.trans ?_
  rw [variance_id_gaussianReal,Real.coe_toNNReal _ (sub_nonneg.mpr ht)]

theorem inc_int (hs : 0 ≤ s) (ht : s ≤ t) : Integrable (inc H s t) μ :=
  (Motion.inc_law H hs ht).hasGaussianLaw.integrable

theorem noise_center (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1) :
    ∫ z, noise H s t z ∂μ = 0 := by
  unfold noise
  rw [integral_sub ((inc_int H hs ht).const_mul _) ((inc_int H (hs.trans ht) hr).const_mul _),
    integral_const_mul,integral_const_mul,inc_center H hs ht,inc_center H (hs.trans ht) hr]
  ring

theorem both (ht : s ≤ t) (hr : t ≤ 1) :
    IndepFun (earlier H s) (fun z => (inc H s t z,inc H t 1 z)) μ := by
  let f (w : NNReal → ℝ) := (w (t.toNNReal-s.toNNReal),
    w ((1:ℝ).toNNReal-s.toNNReal) - w (t.toNNReal-s.toNNReal))
  have hf : Measurable f := (measurable_pi_apply _).prodMk
    ((measurable_pi_apply _).sub (measurable_pi_apply _))
  have hi := ((Motion.process H).indepFun_shift s.toNNReal).symm.comp measurable_id hf
  simp only [Function.comp_def,f,add_tsub_cancel_of_le (Real.toNNReal_mono ht),
    add_tsub_cancel_of_le (Real.toNNReal_mono (ht.trans hr)),sub_sub_sub_cancel_right] at hi
  exact hi

theorem halves (ht : s ≤ t) (hr : t ≤ 1) : IndepFun (inc H s t) (inc H t 1) μ := by
  let u : Iic t.toNNReal := ⟨s.toNNReal,Real.toNNReal_mono ht⟩
  let v : Iic t.toNNReal := ⟨t.toNNReal,mem_Iic.mpr le_rfl⟩
  have hi := ((Motion.process H).indepFun_shift t.toNNReal).symm.comp
    ((measurable_pi_apply (X := fun _ : Iic t.toNNReal => ℝ) v).sub (measurable_pi_apply u))
    (measurable_pi_apply ((1:ℝ).toNNReal - t.toNNReal))
  simp only [Function.comp_def,add_tsub_cancel_of_le (Real.toNNReal_mono hr)] at hi
  exact hi

end RegularCapacity.Regression
end

/-!
# Conditioning the Brownian bridge on all earlier coordinates and its right endpoint
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Regression

open MeasureTheory Filter Topology Set
open ProbabilityTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {B : NNReal → Ω → ℝ} (H : IsPreBrownianReal B μ) {s t r : ℝ}

theorem orthogonal (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1) :
    IndepFun (inc H s 1) (noise H s t) μ := by
  have he : inc H s 1 = inc H s t + inc H t 1 := by
    funext z
    simp only [Pi.add_apply,inc]
    abel
  rw [he]
  exact normal_pair (Motion.inc_law H hs ht).hasGaussianLaw
    (Motion.inc_law H (hs.trans ht) hr).hasGaussianLaw
    (halves H ht hr) (inc_var H hs ht) (inc_var H (hs.trans ht) hr)

theorem bridge (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1) :
    IndepFun (observe H s) (noise H s t) μ := by
  let f : ℝ × ℝ → ℝ × ℝ := fun p => (p.1+p.2,(1-t)*p.1 - (t-s)*p.2)
  have hf : Measurable f := by unfold f; fun_prop
  have hi : IndepFun (earlier H s) (fun z => (inc H s 1 z,noise H s t z)) μ := by
    have he : (fun z => (inc H s 1 z,noise H s t z)) =
        f ∘ (fun z => (inc H s t z,inc H t 1 z)) := by
      funext z
      apply Prod.ext
      · dsimp only [f,Function.comp_apply,inc]
        abel
      · rfl
    rw [he]
    exact (both H ht hr).comp measurable_id hf
  have hj := regroup (earlier_meas H s) (inc_meas H s 1) (noise_meas H s t)
    hi (orthogonal H hs ht hr)
  let u : Iic s.toNNReal := ⟨s.toNNReal,mem_Iic.mpr le_rfl⟩
  let g (p : (Iic s.toNNReal → ℝ) × ℝ) := (p.1,p.1 u + p.2)
  have hg : Measurable g := measurable_fst.prodMk
    (((measurable_pi_apply u).comp measurable_fst).add measurable_snd)
  have he : observe H s = g ∘ (fun z => (earlier H s z,inc H s 1 z)) := by
    funext z
    change (_, Motion.X H 1 z) = (_, Motion.X H s z + (Motion.X H 1 z - Motion.X H s z))
    rw [add_sub_cancel]
  rw [he]
  exact hj.comp hg measurable_id

end RegularCapacity.Regression
end

/-!
# Centering against a payoff seen by a larger observation
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Regression

open MeasureTheory Filter Topology Set
open ProbabilityTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem center {S : Type*} [MeasurableSpace S] {U : Ω → S} {X Y : Ω → ℝ}
    (hU : Measurable U) (hx : Measurable X) (hi : IndepFun U X μ) (hx' : Integrable X μ)
    {m : MeasurableSpace Ω} (hm : m ≤ MeasurableSpace.comap U inferInstance)
    (hz : ∫ w, X w ∂μ = 0)
    (hy : Measurable[MeasurableSpace.comap U inferInstance] Y) (hxy : Integrable (X*Y) μ) :
    μ[X*Y | m] =ᵐ[μ] 0 := by
  have hind : Indep (MeasurableSpace.comap X inferInstance) (MeasurableSpace.comap U inferInstance)
      μ := hi.symm
  have hf : Measurable[MeasurableSpace.comap X inferInstance] X := Measurable.of_comap_le le_rfl
  have h₀ := condExp_indep_eq (μ := μ) hx.comap_le hU.comap_le hf.stronglyMeasurable hind
  have h : μ[X*Y | MeasurableSpace.comap U inferInstance] =ᵐ[μ] 0 := by
    refine (condExp_mul_of_stronglyMeasurable_right hy.stronglyMeasurable hxy hx').trans ?_
    filter_upwards [h₀] with w hw
    simp only [Pi.mul_apply,hw,hz,zero_mul,Pi.zero_apply]
  exact (condExp_condExp_of_le (μ := μ) (f := X * Y) hm hU.comap_le).symm.trans
    ((condExp_congr_ae h).trans (EventuallyEq.of_eq condExp_zero))

omit [IsProbabilityMeasure μ] in
theorem linear_zero {X Y : Ω → ℝ} {m : MeasurableSpace Ω} {c d : ℝ}
    (hx : Integrable X μ) (hy : Integrable Y μ)
    (he : μ[c • X - d • Y | m] =ᵐ[μ] 0) :
    (fun w => c * (μ[X | m]) w) =ᵐ[μ] fun w => d * (μ[Y | m]) w := by
  filter_upwards [he,condExp_sub (hx.smul c) (hy.smul d) m,
    condExp_smul (μ := μ) c X m,condExp_smul (μ := μ) d Y m] with w hw h₁ h₂ h₃
  rw [h₁,Pi.sub_apply,h₂,h₃] at hw
  exact sub_eq_zero.mp hw

end RegularCapacity.Regression
end
