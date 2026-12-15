import RegularCapacity.Columns.Majorants

/-!
# Localizing uniformly bounded weak convergence

Approximate an indicator in the time variable. The error estimate
uses the same bound for every member of the sequence.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Columns

open MeasureTheory Filter Topology Set
open Endpoint

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {v f : ℝ → ℝ}
variable {u : ℕ → ℝ → ℝ} {B : ℝ}

structure BoundedWeakLimit (μ : Measure ℝ) (u : ℕ → ℝ → ℝ) (v : ℝ → ℝ) : Prop where
  test : ∀ ψ, Continuous ψ → HasCompactSupport ψ → (∀ t, ψ t ∈ Icc 0 1) →
    Tendsto (fun n => ∫ t, ψ t*u n t ∂μ) atTop (𝓝 (∫ t, ψ t*v t ∂μ))
  measurable : ∀ n, Measurable (u n)
  terminal : Measurable v
  bound : ∃ B > 0, (∀ n t, |u n t| ≤ B) ∧ ∀ t, |v t| ≤ B

theorem restrict_error {S : Set ℝ} (hS : MeasurableSet S)
    (hv : Measurable v) (hB : ∀ t, |v t| ≤ B)
    (hf : Measurable f) (hb : ∀ t, f t ∈ Icc (0:ℝ) 1) :
    |(∫ t in S, v t ∂μ)-(∫ t, f t*v t ∂μ)| ≤
      (∫ t, |S.indicator (fun _ => (1:ℝ)) t-f t| ∂μ)*B := by
  let g : ℝ → ℝ := S.indicator (fun _ => 1)
  have hi : Integrable g μ := (integrable_const _).indicator hS
  have hj := range_integrable μ le_rfl hf hb
  have he : Integrable (fun t => g t*v t) μ := by
    simpa only [mul_comm (v _)] using
      hi.bdd_mul hv.aestronglyMeasurable
        (Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact hB t)
  have he' : Integrable (fun t => f t*v t) μ := by
    simpa only [mul_comm (v _)] using
      hj.bdd_mul hv.aestronglyMeasurable
        (Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact hB t)
  have hs : S.indicator v = (fun t => g t*v t) := by
    ext t
    by_cases ht : t ∈ S <;> simp [g,ht]
  rw [← integral_indicator hS,hs,← integral_sub he he',← integral_mul_const]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono (he.sub he').abs ((hi.sub hj).abs.mul_const _)
  intro t
  simp only [Pi.sub_apply,← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (hB t) (abs_nonneg _)

theorem BoundedWeakLimit.localize (H : BoundedWeakLimit μ u v) {S : Set ℝ} (hS : MeasurableSet S) :
    Tendsto (fun n => ∫ t in S, u n t ∂μ) atTop (𝓝 (∫ t in S, v t ∂μ)) := by
  obtain ⟨C,hC,hn,hv⟩ := H.bound
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hi (t) : S.indicator (fun _ => (1:ℝ)) t ∈ Icc (0:ℝ) 1 := by
    by_cases ht : t ∈ S <;> simp [ht]
  obtain ⟨g,hg,hb,hk,he⟩ := continuous_approx (μ := μ) (ε := ε/3/C)
    (by positivity) le_rfl (measurable_const.indicator hS) hi
  have h := (le_div_iff₀ hC).mp he
  filter_upwards [Metric.tendsto_nhds.mp (H.test g hg (hk rfl) hb)
    (ε/3) (by positivity)] with n hi
  have h₁ := (restrict_error hS (H.measurable n) (hn n) hg.measurable hb).trans h
  have h₂ := (restrict_error hS H.terminal hv hg.measurable hb).trans h
  rw [Real.dist_eq] at hi ⊢
  exact abs_lt.mpr (by constructor <;> linarith [(abs_le.mp h₁).1,(abs_le.mp h₁).2,
    (abs_le.mp h₂).1,(abs_le.mp h₂).2,(abs_lt.mp hi).1,(abs_lt.mp hi).2])
end RegularCapacity.Columns
end
