import RegularCapacity.Smoothing.Left

/-!
# Strict positivity of the terminal row rate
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

theorem strict_decrease (hq : 0 < q) (hq₁ : q ≤ 1)
    (hd : Optimum (natural H) (endpoint H) P D) : row H D q < row H D 0 := by
  have hn : (filtration H).predict q D ≠ (filtration H).predict 0 D := by
    intro he
    let c := ∫ ω, D ω ∂μ
    have hm : ⇑((filtration H).predict q D) =ᵐ[μ] (fun _ => c) := by
      rw [he]
      exact ((natural H).prediction 0 D).trans (initial_cond H D)
    have ha : ∀ᵐ y ∂gaussianReal 0 q, -c ≤ y := by
      apply (((motion H).hasLaw_eval q).ae_iff (p := fun x => -c ≤ x)
        (measurableSet_setOfPred.mp (measurableSet_le measurable_const measurable_id))).1
      filter_upwards [payoff_nonneg H hd hq₁,hm] with ω h he'
      rw [he'] at h
      exact neg_le_iff_add_nonneg.mpr h
    have hb : ∀ᵐ y : ℝ, -c ≤ y := (gaussianReal_absolutelyContinuous' 0 hq.ne').ae_le ha
    have hz : volume (Iio (-c)) = 0 := by simpa only [ae_iff,not_le,Iio] using hb
    rw [Real.volume_Iio] at hz
    exact ENNReal.top_ne_zero hz
  have hh := sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.mpr hn))
  rw [step_energy _ q.coe_nonneg] at hh
  exact mul_lt_mul_of_pos_left (sub_pos.mp hh) (Bridge.pos H)

theorem row_limit (hq : 0 < q) (hq₁ : q ≤ 1) (D : Lp ℝ 2 μ) :
    Tendsto (row H D) (𝓝[<] (q:ℝ)) (𝓝 (row H D q)) := by
  have he := (Bridge.antitone H D).tendsto_leftLim q
  rwa [Bridge.left_eq H D ⟨NNReal.coe_pos.2 hq,NNReal.coe_le_coe.2 hq₁⟩] at he

theorem to_endpoint (hq₁ : q ≤ 1) (hd : Optimum (natural H) (endpoint H) P D)
    (hs : ∀ u ∈ Ico 0 (q:ℝ), row H D u < capacityAt P.h u)
    {u : ℝ} (hu : u ∈ Ioo 0 (q:ℝ)) :
    Slack.avg (row H D) 0 u ≤ Slack.avg (row H D) u q := by
  have hq : 0 < q := NNReal.coe_pos.1 (hu.1.trans hu.2)
  have ht := row_limit H hq hq₁ D
  have h := ((tendsto_const_nhds (x := row H D u)).sub ht).div
    ((tendsto_id.mono_left nhdsWithin_le_nhds).sub (tendsto_const_nhds (x := u))) (sub_ne_zero.2 hu.2.ne')
  apply ge_of_tendsto h
  filter_upwards [Ioo_mem_nhdsLT hu.2] with v hv
  exact direction H hd le_rfl hu.1 hv.1 (hv.2.le.trans (NNReal.coe_le_coe.2 hq₁))
    fun x hx => hs x ⟨hx.1,hx.2.trans_lt hv.2⟩

theorem rate_positive (hq : 0 < q) (hq₁ : q ≤ 1) (hd : Optimum (natural H) (endpoint H) P D)
    (hs : ∀ u ∈ Ico 0 (q:ℝ), row H D u < capacityAt P.h u)
    (hm : Monotone U) (hl : LipschitzWith 1 U) (h : Represents H D q U) :
    0 < threshold (natural H) (endpoint H)*energy (deriv (displacement q U))/q := by
  have hp := NNReal.coe_pos.2 hq
  have ht := row_limit H hq hq₁ D
  have h₁ := ((tendsto_const_nhds (x := row H D 0)).sub ht).div
    ((tendsto_id.mono_left nhdsWithin_le_nhds).sub (tendsto_const_nhds (x := (0:ℝ)))) (sub_ne_zero.2 hp.ne')
  refine lt_of_lt_of_le (div_pos (sub_pos.mpr (strict_decrease H hq hq₁ hd)) (sub_pos.2 hp))
    (le_of_tendsto_of_tendsto h₁ (left_rate H hq hm hl h) ?_)
  filter_upwards [Ioo_mem_nhdsLT hp] with u hu
  exact to_endpoint H hq₁ hd hs hu

end RegularCapacity.Smoothing
end
