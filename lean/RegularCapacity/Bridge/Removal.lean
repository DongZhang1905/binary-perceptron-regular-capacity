import RegularCapacity.Bridge.Exterior

/-!
# Removing the Brownian bridge on every uniformly slack interval
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Bridge

open MeasureTheory Filter Topology Set
open ProbabilityTheory Projection RegularCapacity.Positive
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}
variable {B : NNReal → Ω → ℝ}
open Brownian Tightness
variable (H : IsPreBrownianReal B μ) {s t r : NNReal}
variable [IsProbabilityMeasure μ] {P : Columns.Path} {D : Lp ℝ 2 μ}

omit [IsProbabilityMeasure μ] in
theorem hist_is_measurable (r : NNReal) : Measurable (hist H r) :=
  (hist_meas H _).mono (info_le H _) le_rfl

theorem cut_predictor (h : s ≤ t) (hr : t ≤ r) (D : Lp ℝ 2 μ)
    (hd : AEStronglyMeasurable[sees (exterior H s t)] D μ) :
    AEStronglyMeasurable[sees (cut H s t r)] (μ[D | info H r]) μ := by
  have he := (cut_known H (h.trans hr) t)
  rw [info_eq] at he ⊢
  exact reduction (hist_is_measurable H r) (future_meas H r) ((motion H).indepFun_shift r).symm
    he ((Lp.memLp D).integrable (by norm_num)) (hd.mono (rebuild H s hr))

theorem retained (h : s ≤ t) (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1)
    (hv : u ∉ Ioo (s:ℝ) (t:ℝ)) (W : Lp ℝ 2 μ)
    (hw : AEStronglyMeasurable[sees (exterior H s t)] W μ) :
    AEStronglyMeasurable[sees (exterior H s t)] (μ[W | (natural H).sigma u]) μ := by
  rcases le_or_gt u s with hs|hs
  · have he : (natural H).sigma u ≤ sees (exterior H s t) :=
      ((natural H).mono hs).trans (past_le H s t)
    exact stronglyMeasurable_condExp.aestronglyMeasurable.mono he
  have ht : (t:ℝ) ≤ u := le_of_not_gt fun hu' => hv ⟨hs,hu'⟩
  have hr : t ≤ u.toNNReal := NNReal.coe_le_coe.1 (by rw [Real.coe_toNNReal _ hu.1]; exact ht)
  have h' := (cut_predictor H h hr W hw).mono (cut_le H s hr)
  unfold info at h'
  rwa [Real.coe_toNNReal _ hu.1] at h'

/-- The entire optimal terminal correction is a function of the past
up to s and observations from t onward. -/
theorem removal (h : s ≤ t) (ht : t ≤ 1) (hd : Optimum (natural H) (endpoint H) P D)
    (hs : SlackOn (natural H) (endpoint H) P D (Ioo (s:ℝ) (t:ℝ))) :
    AEStronglyMeasurable[sees (exterior H s t)] D μ := by
  apply erase H (revealed H) (endpoint_ae H) hd hs (exterior_meas H s t).comap_le
    _ (retained H h)
  exact (outside H ht s).aestronglyMeasurable.congr
    ((endpoint_ae H).trans (obs_eq H 1)).symm

theorem end_predictor (h : s ≤ t) (ht : t ≤ 1) (hd : Optimum (natural H) (endpoint H) P D)
    (hs : SlackOn (natural H) (endpoint H) P D (Ioo (s:ℝ) (t:ℝ))) :
    AEStronglyMeasurable[sees (ends H s t)]
      (((natural H).past μ).predict t D) μ :=
  ((cut_predictor H h le_rfl D (removal H h ht hd hs)).mono (cut_end H s t)).congr
    ((natural H).prediction t D).symm

end RegularCapacity.Bridge
end
