import RegularCapacity.Seed.Balance
import RegularCapacity.Slide.Sparse

/-!
# Adding a vanishing fraction of a positive-density reference martingale
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Seed

open MeasureTheory Filter Topology Set
open ProbabilityTheory ScalarClock
open Stochastic (Integrand ito)
open scoped InnerProductSpace
open MathFin.FilteredIto.CommonPredictable
open Noise (Space head)
open Warp (Clock)
open RegularCapacity.Positive (endpoint endpoint_ae)
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : NNReal → Ω → ℝ} (H : IsPreBrownianReal W μ) {s t : ℝ}
open Pulse (Trial Batch)
open Slide (fraction copies blend)
variable {n k : ℕ} {δ a ε η : ℝ}
variable (T U : Trial μ)

def mix (n : ℕ) : Batch μ := ⟨n+1,Nat.succ_pos _,copies n U T⟩

theorem positive_mix (n : ℕ) (h : ∀ᵐ t ∂timeMeasure, 0 < U.clock.d t) :
    ∀ᵐ t ∂timeMeasure, 0 < (mix T U n).clock.d t := by
  filter_upwards [h] with t ht
  change 0 < Slide.avg (fun i : Fin (n+1) => (copies n U T i).clock.d t)
  rw [Slide.cons_eval n U T (fun v => v.clock.d t),blend]
  have hh : 0 ≤ 1 - fraction n := sub_nonneg.mpr (by
    rw [fraction,div_le_iff₀ (by positivity)]
    simp)
  exact add_pos_of_pos_of_nonneg (mul_pos (Slide.fraction_pos _) ht)
    (mul_nonneg hh (T.clock.nonneg _))

theorem time_mix (n : ℕ) (t : ℝ) :
    |(mix T U n).clock.time t - T.clock.time t| ≤ fraction n := by
  rw [Pulse.Batch.time]
  have hh := Slide.cons_eval n U T (fun v => v.clock.time t)
  change |Slide.avg (fun i : Fin (n+1) => (copies n U T i).clock.time t) - T.clock.time t| ≤ _
  rw [hh]
  exact Slide.blend_clock n (U.clock.range t) (T.clock.range t)

theorem test_mix (n : ℕ) {φ : ℝ → ℝ} (hφ : Pulse.Test φ) (t : ℝ) :
    |(mix T U n).eval φ t - Pulse.observe φ (T.state t)| ≤ 2 * fraction n := by
  have hh := Slide.cons_eval n U T (fun v => Pulse.observe φ (v.state t))
  change |Slide.avg (fun i : Fin (n+1) => Pulse.observe φ ((copies n U T i).state t)) -
    Pulse.observe φ (T.state t)| ≤ _
  rw [hh]
  exact Slide.blend_eval n (hφ.norm _) (hφ.norm _)

theorem error_mix (n : ℕ) (u : Space) :
    Warp.error u (mix T U n).speed ≤ Warp.error u T.speed + fraction n * Warp.error u U.speed := by
  rw [Slide.error_ae u (mix T U n).speed_ae]
  have hh := Slide.mean_error (Nat.succ_pos n) u
    (F := fun i : Fin (n+1) => ⇑(copies n U T i).speed) (fun _ => Lp.memLp _)
  have he := Slide.cons_eval n U T (fun v => Warp.error u v.speed)
  exact hh.trans (he.trans_le (Slide.blend_cost n _ (Warp.error_nonneg _ _)))

theorem sufficient {P : Columns.Path} (hd : Slide.Tolerance ε η a δ)
    (hs : ∀ t ∈ Icc (0:ℝ) 1, |T.clock.time t - t| ≤ δ)
    (hu : Warp.error (Panel.target P) T.speed ≤ δ)
    (hl : Panel.accurate P T (√(2*δ) + √δ))
    (hb : ∀ D : Clock, D.deviation ≤ 16*a → ‖D.embed (Panel.target P) - Panel.target P‖^2 ≤ η/6) :
    ∃ S : Batch μ, S.Standard ∧ Warp.error (Panel.target P) S.speed ≤ ε ∧
      ∀ φ, Pulse.Test φ → ∀ t ∈ Icc (0:ℝ) 1, |S.eval φ t - (P.state t).eval φ| ≤ ε := by
  let V := coin T.valid
  obtain ⟨n,hn,hc⟩ := Slide.Tolerance.auxiliary hd.mesh.1 (Panel.target P) V.speed
  let B := mix T V n
  have hm : Slide.Regular B.clock a := by
    intro t ht
    exact (abs_sub_le _ (T.clock.time t) _).trans
      ((add_le_add ((time_mix T V n t).trans hn) (hs t ht)).trans hd.clock)
  obtain ⟨S,hS,he,ht⟩ := B.standardize (Panel.target P) hd.width hm
    (positive_mix T V n (positive T.valid)) hb
  refine ⟨S,hS,?_,?_⟩
  · have hy : Warp.error (Panel.target P) B.speed ≤ δ+δ :=
      (error_mix T V n _).trans (add_le_add hu hc)
    exact he.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hy (by norm_num))).trans hd.error)
  intro φ hφ t h
  refine (abs_sub_le _ (B.eval φ t) _).trans (le_trans ?_ hd.laws)
  refine add_le_add (ht φ hφ t h) ((abs_sub_le _ (Pulse.observe φ (T.state t)) _).trans ?_)
  exact add_le_add ((test_mix T V n hφ t).trans (by linarith only [hn])) (hl _ hφ _ h)

end RegularCapacity.Seed
end

/-!
# Uniform unit-rate approximation from arbitrarily fine sign grids
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Seed

open MeasureTheory Filter Topology Set
open ProbabilityTheory ScalarClock
open Stochastic (Integrand ito)
open scoped InnerProductSpace
open MathFin.FilteredIto.CommonPredictable
open Noise (Space head)
open Warp (Clock)
open RegularCapacity.Positive (endpoint endpoint_ae)
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : NNReal → Ω → ℝ} (H : IsPreBrownianReal W μ) {s t : ℝ}
open Pulse (Trial Batch)
open Slide (fraction copies blend)
variable {n k : ℕ} {δ a ε η : ℝ}
variable (T U : Trial μ)

open Panel Columns

/-- All grid observations are predictions of one centered sign. The energy
condition in each grid cell involves the mean speed of that same sign. -/
def Realizes (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Path) : Prop :=
  ∀ e > (0:ℝ), ∃ (k : ℕ) (δ : ℝ), Sampling.Uniform δ k ∧ δ ≤ e ∧
    ∃ T : Trial μ, Tracks δ k P T

def Approximation (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Path) (ε : ℝ) : Prop :=
  ∃ S : Batch μ, S.Standard ∧ Warp.error (target P) S.speed ≤ ε ∧
    ∀ φ, Pulse.Test φ → ∀ t ∈ Icc (0:ℝ) 1, |S.eval φ t - (P.state t).eval φ| ≤ ε

theorem uniform {P : Path} (hp : Full P) (h : Realizes μ P) (hε : 0 < ε) :
    Approximation μ P ε := by
  obtain ⟨η,a,_,hu,hv,ha,hn,hb⟩ := Slide.choose_width (target P) hε
  obtain ⟨k,δ,hd,hh,T,hT⟩ := h (a^2/2) (half_pos (pow_pos ha.1 2))
  obtain ⟨S,hc,he,hl⟩ := Panel.approximate hT hp hd hd.1
  have ht : Slide.Tolerance ε η a δ := ⟨hε,hu,hv,ha,hn,hd.1,hh⟩
  exact sufficient S ht hc he hl hb

end RegularCapacity.Seed
end
