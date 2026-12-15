import RegularCapacity.Smoothing.Limit

/-!
# The one-sided row cost at the end of an initially slack interval
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Smoothing

open MeasureTheory Filter Topology Set
open Polarization Bridge Remaining
open ProbabilityTheory Projection RegularCapacity.Positive
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}
variable {B : NNReal → Ω → ℝ}
open Brownian Tightness
variable (H : IsPreBrownianReal B μ) {s t r : NNReal}
variable [IsProbabilityMeasure μ] {P : Columns.Path} {D : Lp ℝ 2 μ}
variable {q : NNReal}
variable {U f : ℝ → ℝ}

def size (q : NNReal) (u : ℝ) := Real.sqrt (((q:ℝ)-u)/q)

theorem size_limit (hq : 0 < q) : Tendsto (size q) (𝓝[<] (q:ℝ)) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · have hh : Continuous (size q) := by unfold size; fun_prop
    simpa [size] using (hh.tendsto q).mono_left (nhdsWithin_le_nhds (s := Iio (q:ℝ)))
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact Real.sqrt_pos.2 (div_pos (sub_pos.mpr hu) (NNReal.coe_pos.mpr hq))

theorem match_time (hq : 0 < q) {u : ℝ} (hu : u ∈ Ioo 0 (q:ℝ)) :
    Earlier q u.toNNReal (size q u) ∧ (q:ℝ)-u = q*(size q u)^2 := by
  have h := NNReal.coe_pos.2 hq
  have he : (size q u)^2 = ((q:ℝ)-u)/q := Real.sq_sqrt
    (div_nonneg (sub_nonneg.mpr hu.2.le) h.le)
  have hi : q*(size q u)^2 = (q:ℝ)-u := by rw [he,mul_div_cancel₀ _ h.ne']
  refine ⟨⟨Real.sqrt_nonneg _,?_,?_⟩,hi.symm⟩
  · have hh : (size q u)^2 ≤ 1 := by rw [he,div_le_iff₀ h]; linarith [hu.1]
    nlinarith only [hh]
  rw [Real.coe_toNNReal _ hu.1.le]
  linarith only [hi]

theorem left_rate (hq : 0 < q) (hm : Monotone U) (hl : LipschitzWith 1 U)
    (h : Represents H D q U) :
    Tendsto (fun u => Slack.avg (row H D) u q) (𝓝[<] (q:ℝ))
      (𝓝 (threshold (natural H) (endpoint H)*energy (deriv (displacement q U))/q)) := by
  let a := threshold (natural H) (endpoint H)
  have hd := (derivative (displacement_lipschitz hm hl q)).comp (size_limit hq)
  refine ((hd.const_mul a).div_const (q:ℝ)).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (NNReal.coe_pos.2 hq)] with u hu
  obtain ⟨hv,he⟩ := match_time hq hu
  have hc := error_change H hv hl.continuous.measurable h
  rw [Real.coe_toNNReal u hu.1.le] at hc
  rw [Slack.avg,hc,he]
  simp only [Function.comp_apply,a,div_eq_mul_inv,mul_inv_rev]
  ring

end RegularCapacity.Smoothing
end
