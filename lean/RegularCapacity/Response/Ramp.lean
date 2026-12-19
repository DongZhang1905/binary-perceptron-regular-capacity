import RegularCapacity.Response.Projection

/-!
# Removing one increment gives an independent Gaussian process
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Response

open MeasureTheory Filter Topology Set
open ProbabilityTheory Projection RegularCapacity.Positive Brownian
open scoped InnerProductSpace
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {B : NNReal → Ω → ℝ} (H : IsPreBrownianReal B μ)
variable {D W : Lp ℝ 2 μ} {P : Columns.Path} {s t : NNReal}
open Bridge

def ramp (s t u : NNReal) : ℝ :=
  ((min u t:NNReal) - ((min u s:NNReal):ℝ)) / ((t:ℝ)-s)

theorem ramp_nonneg (h : s < t) (u : NNReal) : 0 ≤ ramp s t u :=
  div_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 (min_le_min_left u h.le)))
    (sub_nonneg.2 (NNReal.coe_le_coe.2 h.le))

theorem ramp_start (h : s < t) {u : NNReal} (hu : u ≤ s) : ramp s t u = 0 := by
  simp [ramp,min_eq_left (hu.trans h.le),min_eq_left hu]

theorem ramp_end (h : s < t) {u : NNReal} (hu : t ≤ u) : ramp s t u = 1 := by
  rw [ramp,min_eq_right hu,min_eq_right (h.le.trans hu)]
  exact div_self (sub_ne_zero.mpr (NNReal.coe_lt_coe.mpr h).ne')

theorem ramp_mono (h : s < t) : Monotone (ramp s t) := by
  intro u v huv
  rcases le_total u s with hu|hu
  · rw [ramp_start h hu]
    exact ramp_nonneg h v
  simp only [ramp,min_eq_right hu,min_eq_right (hu.trans huv)]
  exact div_le_div_of_nonneg_right
    (sub_le_sub (NNReal.coe_le_coe.2 (min_le_min_right t huv)) le_rfl)
    (sub_nonneg.2 (NNReal.coe_le_coe.2 h.le))

def erase (s t : NNReal) (ω : Ω) (u : NNReal) :=
  obs H u ω - ramp s t u * delta H s t ω

omit [IsProbabilityMeasure μ] in
theorem erase_meas (s t : NNReal) : Measurable (erase H s t) :=
  Measurable.of_eval fun u => (obs_meas H u).sub (measurable_const.mul (meas_delta H _ _))

theorem cov (s t u : NNReal) :
    covariance (obs H u) (delta H s t) μ =
    ((min u t:NNReal):ℝ) - ((min u s:NNReal):ℝ) := by
  have hf i := ((motion H).isGaussianProcess.hasGaussianLaw_eval i).memLp_two
  rw [delta,covariance_sub_right (hf u) (hf t) (hf s),
    (motion H).covariance_eval,(motion H).covariance_eval]

theorem var_delta (h : s < t) : covariance (delta H s t) (delta H s t) μ = (t:ℝ) - s := by
  have hf i := ((motion H).isGaussianProcess.hasGaussianLaw_eval i).memLp_two
  have hd : MemLp (delta H s t) 2 μ := (hf t).sub (hf s)
  change covariance (obs H t - obs H s) (delta H s t) μ = _
  rw [covariance_sub_left (hf t) (hf s) hd,cov,cov]
  simp [min_eq_left h.le,min_eq_right h.le]

theorem erased_indep (h : s < t) : IndepFun (erase H s t) (delta H s t) μ := by
  let X (u : NNReal) (ω : Ω) := erase H s t ω u
  let Y (_ : Unit) := delta H s t
  have hg : IsGaussianProcess (Sum.elim X Y) μ := by
    apply (motion H).isGaussianProcess.of_isGaussianProcess
    rintro (u|_)
    · exact ⟨{u,s,t},
        { toFun x := x ⟨u,by simp⟩ - ramp s t u * (x ⟨t,by simp⟩ - x ⟨s,by simp⟩)
          map_add' x y := by simp; ring
          map_smul' c x := by simp; ring }, by simp [X,erase,delta]⟩
    exact ⟨{s,t},
      { toFun x := x ⟨t,by simp⟩ - x ⟨s,by simp⟩
        map_add' x y := by simp; ring
        map_smul' c x := by simp; ring }, by simp [Y,delta]⟩
  have hf i := ((motion H).isGaussianProcess.hasGaussianLaw_eval i).memLp_two
  have hd : MemLp (delta H s t) 2 μ := (hf t).sub (hf s)
  have he (u : NNReal) (v : Unit) : covariance (X u) (Y v) μ = 0 := by
    unfold X Y erase
    rw [covariance_fun_sub_left (hf u) (hd.const_mul _) hd,covariance_const_mul_left,
      cov,var_delta H h,ramp,div_mul_cancel₀ _ (sub_ne_zero.mpr (NNReal.coe_lt_coe.mpr h).ne'),
      sub_self]
  have hi := hg.indepFun_of_covariance_eq_zero
    (fun u => ((measurable_pi_apply u).comp (erase_meas H s t)).aemeasurable)
    (fun _ => (meas_delta H s t).aemeasurable) he
  exact hi.comp measurable_id (measurable_pi_apply ())

theorem reflect_law (h : s < t) :
    IdentDistrib (fun ω => (erase H s t ω,delta H s t ω))
      (fun ω => (erase H s t ω,-delta H s t ω)) μ μ := by
  have hi := erased_indep H h
  have hj : IndepFun (erase H s t) (-delta H s t) μ := hi.comp measurable_id measurable_neg
  have hd : HasLaw (delta H s t) (gaussianReal 0 (nndist (t:ℝ) s)) μ :=
    (motion H).hasLaw_sub t s
  have hn := gaussianReal_neg hd
  rw [neg_zero] at hn
  have hm := (erase_meas H s t).aemeasurable (μ := μ)
  refine ⟨hm.prodMk hd.aemeasurable,hm.prodMk hn.aemeasurable,?_⟩
  exact (hi.map_prod_eq_prod_map_map hm hd.aemeasurable).trans (by
    rw [(hd.identDistrib hn).map_eq]
    exact (hj.map_prod_eq_prod_map_map hm hn.aemeasurable).symm)

end RegularCapacity.Response
end
