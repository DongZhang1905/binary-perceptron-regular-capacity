import RegularCapacity.Weave.Project
import RegularCapacity.ScalarScale.Ratio

/-!
# Every full weak column path admits the requisite Brownian grid signs
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Weave

open MeasureTheory Filter Topology Set
open ProbabilityTheory Projection Columns Canonical Brownian Action Sampling
open scoped InnerProductSpace
open Smoothing (normal)
open Pulse (Trial)
open Noise (Space head)
variable {δ a : ℝ} {k i j : ℕ} {P : Path}
  {c : Vec k} {X : ℕ → Input k → ℝ} {Y : Action.L2} {f : Input k → ℝ}

theorem target_energy (hd : Uniform δ k) (P : Path) (hi : i < k) :
    Panel.energy δ (Panel.target P) i = Sampling.cell P δ i := by
  have h : (∫ r in Panel.cell δ i, Panel.target P r ^ 2 ∂ScalarClock.timeMeasure) =
      ∫ r in Panel.cell δ i, P.h r ^ 2 ∂ScalarClock.timeMeasure :=
    integral_congr_ae (ae_restrict_of_ae ((Panel.target_ae P).fun_comp (· ^ 2)))
  rw [Panel.energy,h,ScalarClock.timeMeasure,Measure.restrict_restrict (Panel.measurable δ i),
    inter_eq_self_of_subset_left (Panel.inside hd hi)]
  rfl

theorem every_grid (hd : Uniform δ k) (hp : Full P) :
    ∃ T : Trial law, Panel.Tracks δ k P T := by
  let c (i : Fin k) := √(Sampling.cell P δ i)
  obtain ⟨X,h⟩ := Sampling.chain hp hd (c := c) (fun _ => ⟨Real.sqrt_nonneg _,le_rfl⟩)
  refine ⟨trial hd h hp,fun _ hi => state_law hd h hp hi,?_⟩
  intro i
  have he := Panel.energy_le (trial hd h hp).speed (Panel.shock δ i)
    (Panel.shock_norm hd i.isLt) (Panel.shock_support hd.1.le i)
  rw [coefficient hd h hp] at he
  rw [target_energy hd P i.isLt]
  exact (Real.sq_sqrt (hd.weights P i).1).symm.trans_le he

theorem fine {e : ℝ} (he : 0 < e) :
    ∃ (k : ℕ) (δ : ℝ), Uniform δ k ∧ δ ≤ e := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1/e)
  have hp := (one_div_pos.mpr he).trans hk
  refine ⟨k,1/(k:ℝ),⟨one_div_pos.mpr hp,by rw [mul_div_cancel₀ _ hp.ne']⟩,?_⟩
  rw [div_le_iff₀ hp,mul_comm]
  exact ((div_lt_iff₀ he).mp hk).le

theorem realizes (hp : Full P) : Seed.Realizes law P := by
  intro e he
  obtain ⟨k,δ,hd,hδ⟩ := fine he
  exact ⟨k,δ,hd,hδ,every_grid hd hp⟩

theorem uniform (hp : Full P) {ε : ℝ} (he : 0 < ε) :
    Seed.Approximation law P ε := Seed.uniform hp (realizes hp) he

theorem approximation (hp : Full P) {ε : ℝ} (he : 0 < ε) :
    ∃ S : Pulse.Batch law, S.Standard ∧ Warp.error P.h S.speed ≤ ε ∧
      ∀ φ, Pulse.Test φ → ∀ t ∈ Icc (0:ℝ) 1, |S.eval φ t - (P.state t).eval φ| ≤ ε := by
  obtain ⟨S,hS,hh,ht⟩ := uniform hp he
  refine ⟨S,hS,le_trans (le_of_eq ?_) hh,ht⟩
  apply integral_congr_ae
  filter_upwards [Panel.target_ae P] with t hn
  rw [Warp.gap,Warp.gap,hn]

end RegularCapacity.Weave
end

/-!
# Fitting the row controls to the available mean of a finite mixture
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Weave

open MeasureTheory Filter Topology Set
open ProbabilityTheory Columns
open Pulse (Batch Trial Test)
open ScalarClock
open Slide (avg)
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : NNReal → Ω → ℝ} {P : Path} {a ε s t : ℝ} {n : ℕ} {φ : ℝ → ℝ}

open Stochastic (Integrand)
open ScalarRow (charge Control Weight offset)
open Projection (deficit)

def weight (S : Batch μ) : Weight where
  val t := ScalarClock.clamp (S.speed t)
  measurable := measurable_const.max (measurable_const.min (Lp.stronglyMeasurable _).measurable)
  bounds _ := clamp_mem _

theorem weight_eq {S : Batch μ} (h : S.Standard) :
    (weight S).val =ᵐ[timeMeasure] ⇑S.speed := by
  filter_upwards [h.nonneg,h.unit,S.square] with t hp he hb
  exact clamp_eq ⟨hp,by nlinarith only [he,hb,sq_nonneg (S.speed t-1)]⟩

theorem loss {S : Batch μ} (h : S.Standard) (u : ℝ → ℝ) :
    (∫ t, ScalarScale.loss u (weight S) t ∂timeMeasure) = Warp.error u S.speed := by
  apply integral_congr_ae
  filter_upwards [weight_eq h] with t ht
  rw [ScalarScale.loss,Warp.gap,ht]

/-- One schedule works at all accuracies, including at the critical load. -/
theorem sufficient (H : IsPreBrownianReal W μ) (ha : 0 < a) (ha' : a ≤ Canonical.value) :
    ∃ p : ℝ → ℝ, ScalarRow.Inverse p ∧ ∀ ε > 0, ∃ (S : Batch Canonical.law)
      (b : ℝ → Lp ℝ 2 μ) (g : Integrand H), S.Standard ∧ Control H p b g ∧
      (∀ᵐ t ∂timeMeasure, a * charge H p b g t ≤ S.speed t ^ 2) ∧
      deficit (RegularCapacity.Positive.endpoint H + offset H p b g) ≤ ε := by
  obtain ⟨P,hp,p,hc,hv⟩ := ScalarScale.approximate H ha ha'
  refine ⟨p,hc,fun ε he => ?_⟩
  obtain ⟨S,hS,hh,_⟩ := approximation hp (show 0 < a*ε^2 by positivity)
  obtain ⟨b,g,hr,hb,hd⟩ := hv (weight S)
  refine ⟨S,b,g,hS,hr,?_,?_⟩
  · filter_upwards [hb,weight_eq hS] with t ht hu
    rwa [hu] at ht
  rw [loss hS] at hd
  exact le_of_sq_le_sq (le_of_mul_le_mul_left (hd.trans hh) ha) he.le

end RegularCapacity.Weave
end
