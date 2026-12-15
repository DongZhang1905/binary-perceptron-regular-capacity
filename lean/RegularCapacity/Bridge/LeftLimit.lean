import RegularCapacity.Bridge.Limit
import RegularCapacity.Bridge.Midpoint

/-!
# Continuity from the left for the natural Brownian predictions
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
variable {u : ℕ → ℝ}

theorem endpoint_predicts (hu : Monotone u) (hu₀ : ∀ n, 0 ≤ u n)
    (hl : Tendsto u atTop (𝓝 (t:ℝ))) (ht : t ≤ 1) :
    Tendsto (fun n => (filtration H).predict (u n) (endpoint H)) atTop
      (𝓝 ((filtration H).predict t (endpoint H))) := by
  have ht₁ : (t:ℝ) ≤ 1 := NNReal.coe_le_coe.2 ht
  rw [tendsto_iff_dist_tendsto_zero]
  have hn : ∀ n, dist ((filtration H).predict (u n) (endpoint H))
      ((filtration H).predict t (endpoint H)) = Real.sqrt ((t:ℝ)-u n) := by
    intro n
    have h := hu.ge_of_tendsto hl n
    rw [dist_comm,ordered_distance _ _ h]
    unfold filtration
    rw [residual_terminal H ⟨hu₀ n,h.trans ht₁⟩,residual_terminal H ⟨t.coe_nonneg,ht₁⟩]
    congr 1
    ring
  simp_rw [hn]
  simpa using ((tendsto_const_nhds (x := (t:ℝ))).sub hl).sqrt

/-- The observation at the limiting time is in the completed union.
This uses the exact L² distance between two predictions of the endpoint. -/
theorem left_observation (hu : Monotone u) (hu₀ : ∀ n, 0 ≤ u n)
    (hl : Tendsto u atTop (𝓝 (t:ℝ))) (ht : t ≤ 1) :
    AEStronglyMeasurable[⨆ n, (natural H).sigma (u n)] (obs H t) μ := by
  obtain ⟨W,hw,he⟩ := prediction_limit (natural H) (endpoint H) hu
  have heq : W = (filtration H).predict t (endpoint H) :=
    tendsto_nhds_unique hw (endpoint_predicts H hu hu₀ hl ht)
  rw [heq] at he
  exact stronglyMeasurable_condExp.aestronglyMeasurable.congr
    (he.symm.trans (((natural H).prediction _ _).trans (terminal_condition H ht)))

/-- Only one coordinate of the history needs a new version, so no
uncountable intersection of probability-one events is involved. -/
theorem left_info (hu : Monotone u) (hu₀ : ∀ n, 0 ≤ u n)
    (hl : Tendsto u atTop (𝓝 (t:ℝ))) (ht : t ≤ 1) {X : Ω → ℝ}
    (hx : AEStronglyMeasurable[info H t] X μ) :
    AEStronglyMeasurable[⨆ n, (natural H).sigma (u n)] X μ := by
  obtain ⟨Y,hy,he⟩ := left_observation H hu hu₀ hl ht
  rw [info_eq] at hx
  obtain ⟨f,hf,h⟩ := factor hx
  let V := fun (ω : Ω) (i : Iic t) => if i.val = t then Y ω else obs H i.val ω
  have hv : Measurable[⨆ n, (natural H).sigma (u n)] V := by
    refine @Measurable.of_eval Ω _ _ (⨆ n, (natural H).sigma (u n)) _ V ?_
    intro i
    by_cases hi : i.val = t
    · simpa only [V,ite_eq_left hi] using hy.measurable
    have hlt := NNReal.coe_lt_coe.2 (i.property.lt_of_ne hi)
    obtain ⟨n,hn⟩ := (hl.eventually_const_lt hlt).exists
    have hm : Measurable[(natural H).sigma (u n)] (obs H i.val) :=
      generated_measurable (obs_meas H) _ _ hn.le
    simpa only [V,ite_eq_right hi] using hm.mono
      (le_iSup (fun j => (natural H).sigma (u j)) n) le_rfl
  refine ⟨f ∘ V,(hf.comp hv).stronglyMeasurable,h.trans ?_⟩
  filter_upwards [he] with ω hw
  apply congrArg f
  funext i
  by_cases hi : i.val = t
  · simp only [V, hist, ite_eq_left hi,hi,hw]
  simp only [V,hist,ite_eq_right hi]

theorem left_predict (hu : Monotone u) (hu₀ : ∀ n, 0 ≤ u n)
    (hl : Tendsto u atTop (𝓝 (t:ℝ))) (ht : t ≤ 1) (D : Lp ℝ 2 μ) :
    Tendsto (fun n => (filtration H).predict (u n) D) atTop
      (𝓝 ((filtration H).predict t D)) := by
  obtain ⟨W,hw,he⟩ := prediction_limit (natural H) D hu
  have ha : (⨆ n, (natural H).sigma (u n)) ≤ info H t :=
    iSup_le fun n => (natural H).mono (hu.ge_of_tendsto hl n)
  have hm := left_info H hu hu₀ hl ht
    (X := μ[D | info H t]) stronglyMeasurable_condExp.aestronglyMeasurable
  have eq := (condExp_condExp_of_le (μ := μ) (f := ⇑D) ha (info_le H t)).symm.trans
    (condExp_of_aestronglyMeasurable' (ha.trans (info_le H t)) hm integrable_condExp)
  have hW : W = (filtration H).predict t D :=
    Lp.ext (he.trans (eq.trans ((natural H).prediction _ _).symm))
  rwa [← hW]

end RegularCapacity.Bridge
end
