import RegularCapacity.Brownian.Observations

/-!
# Natural conditional predictors of Brownian increments
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Brownian

open MeasureTheory Filter Topology Set
open ProbabilityTheory Projection RegularCapacity.Positive
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}
variable {B : NNReal → Ω → ℝ}

variable (H : IsPreBrownianReal B μ) {s t : NNReal}

theorem after (h : s ≤ t) : Measurable[MeasurableSpace.comap (future H s) inferInstance]
    (obs H t - obs H s) := by
  have he : (obs H t - obs H s) = (fun z : NNReal → ℝ => z (t-s)) ∘ future H s := by
    ext ω
    simp [future,add_tsub_cancel_of_le h]
  rw [he]
  exact (measurable_pi_apply _).comp (Measurable.of_comap_le le_rfl)

theorem indep (h : s ≤ t) :
    Indep (MeasurableSpace.comap (obs H t-obs H s) inferInstance) (info H s) μ :=
  indep_of_indep_of_le_left (future_indep H s) (after H h).comap_le

variable [IsProbabilityMeasure μ]

theorem expect_increment (h : s ≤ t) :
    μ[obs H t-obs H s | info H s] =ᵐ[μ] (fun _ => (0:ℝ)) := by
  have ht := motion H
  have he : (∫ ω, (obs H t-obs H s) ω ∂μ) = 0 := by
    rw [integral_sub' (ht.integrable_eval t) (ht.integrable_eval s),
      ht.integral_eval,ht.integral_eval,sub_self]
  have hm := (obs_meas H t).sub (obs_meas H s)
  have hf : Measurable[MeasurableSpace.comap (obs H t - obs H s) inferInstance]
      (obs H t - obs H s) := Measurable.of_comap_le le_rfl
  simpa only [he] using condExp_indep_eq hm.comap_le (info_le H s)
    hf.stronglyMeasurable (indep H h)

theorem conditional (h : s ≤ t) : μ[obs H t | info H s] =ᵐ[μ] obs H s := by
  have hh := motion H
  have he := condExp_sub (hh.integrable_eval t) (hh.integrable_eval s) (info H s)
  rw [condExp_of_stronglyMeasurable (info_le H s) (known H le_rfl).stronglyMeasurable
    (hh.integrable_eval s)] at he
  filter_upwards [he.symm.trans (expect_increment H h)] with ω hw
  exact sub_eq_zero.1 hw

theorem terminal_condition (h : s ≤ 1) :
    μ[endpoint H | info H s] =ᵐ[μ] obs H s :=
  (condExp_congr_ae ((endpoint_ae H).trans (obs_eq H 1))).trans (conditional H h)

theorem residual_terminal {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    ‖((natural H).past μ).residual r (endpoint H)‖^2 = 1-r := by
  let s := r.toNNReal
  have hs : (s : ℝ) = r := Real.coe_toNNReal _ hr.1
  have hl : s ≤ 1 := by rw [← NNReal.coe_le_coe,hs,NNReal.coe_one]; exact hr.2
  have h := terminal_condition H hl
  unfold info at h
  rw [hs] at h
  rw [Information.residual_sq]
  have he := gauss_square ((motion H).hasLaw_sub 1 s)
  refine (integral_congr_ae ?_).trans (he.trans ?_)
  · filter_upwards [(endpoint_ae H).trans (obs_eq H 1),h] with ω hw hx
    rw [hw,hx,Pi.sub_apply]
  · rw [coe_nndist,Real.dist_eq]
    change |(1:ℝ)-(s:ℝ)| = 1-r
    rw [hs,abs_of_nonneg (sub_nonneg.2 hr.2)]

end RegularCapacity.Brownian
end
