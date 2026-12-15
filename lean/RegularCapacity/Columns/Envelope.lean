import RegularCapacity.Columns.Majorants

/-!
# Passing a localized upper bound through a countable infimum
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Columns

open MeasureTheory Filter Topology Set
open Endpoint

def running (v : ℕ → ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => v 0
  | k+1 => fun t => min (running v k t) (v (k+1) t)

variable {μ : Measure ℝ} {u v : ℕ → ℝ → ℝ} {f : ℝ → ℝ}

theorem running_le {i n : ℕ} (h : i ≤ n) (t : ℝ) : running v n t ≤ v i t := by
  induction n with
  | zero => rw [Nat.eq_zero_of_le_zero h]; exact le_rfl
  | succ n ih =>
    rw [running]
    rcases h.eq_or_lt with h|h
    · rw [h]; exact min_le_right _ _
    · exact (min_le_left _ _).trans (ih (Nat.le_of_lt_succ h))

theorem le_running (h : ∀ k t, f t ≤ v k t) (n : ℕ) (t : ℝ) :
    f t ≤ running v n t := by
  induction n with
  | zero => exact h _ _
  | succ n ih => exact le_min ih (h _ _)

theorem running_limit (h : ∀ k t, f t ≤ v k t)
    (he : ∀ t r, f t < r → ∃ k, v k t < r) (t : ℝ) :
    Tendsto (fun n => running v n t) atTop (𝓝 (f t)) := by
  apply tendsto_order.mpr
  refine ⟨fun r hr => Eventually.of_forall fun n => hr.trans_le (le_running h n t),?_⟩
  intro r hr
  obtain ⟨k,hk⟩ := he t r hr
  exact (eventually_ge_atTop k).mono fun _ hn => (running_le hn t).trans_lt hk

theorem Majorant.envelope (hu : ∀ n, Integrable (u n) μ)
    (hv : ∀ k, Majorant μ u (v k))
    (hm : Measurable f) (h₀ : ∀ t, 0 ≤ f t)
    (h : ∀ k t, f t ≤ v k t) (he : ∀ t r, f t < r → ∃ k, v k t < r) :
    Majorant μ u f := by
  have hmaj (n) : Majorant μ u (running v n) := by
    induction n with
    | zero => exact hv 0
    | succ n ih => exact ih.minimum hu (hv (n+1))
  have hi := (hv 0).integrable
  refine ⟨hm,hi.mono' hm.aestronglyMeasurable ?_,?_⟩
  · exact Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs,abs_of_nonneg (h₀ t)]; exact h 0 t
  intro S hS r hr
  have ht : Tendsto (fun n => ∫ t in S, running v n t ∂μ) atTop (𝓝 (∫ t in S, f t ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (v 0)
      (fun n => (hmaj n).measurable.aestronglyMeasurable) hi.integrableOn ?_
      (Eventually.of_forall (running_limit h he))
    intro n
    exact Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs,abs_of_nonneg ((h₀ t).trans (le_running h n t))]
      exact running_le (Nat.zero_le n) t
  obtain ⟨n,hn⟩ := (ht.eventually_lt_const hr).exists
  exact (hmaj n).bound S hS r hn
end RegularCapacity.Columns
end
