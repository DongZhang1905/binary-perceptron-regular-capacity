import RegularCapacity.Columns.Detection
import RegularCapacity.Columns.Envelope
import RegularCapacity.Columns.Weak

/-!
# Upper semicontinuity on all measurable time sets

The localized product limit provides one majorant per positive
test. Their countable lower envelope is the limiting squared affinity.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Columns

open MeasureTheory Filter Topology Set
open Endpoint

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {P : ℕ → Path} {Q : Path}

theorem Path.finite_cost (P : Path) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (fun t => P.h t^2) μ :=
  range_integrable μ le_rfl P.sq_measurable fun _ => ⟨sq_nonneg _,overlap_sq_le⟩

theorem Weak.majorant (H : Weak μ P Q) {z : ℝ → ℝ} (hz : ColumnAdmissible z) :
    Majorant μ (fun n t => (P n).h t^2) (fun t => trial (Q.state t).μ (Q.rate t).μ z) := by
  obtain ⟨c,hc,_,hb⟩ := hz.2
  have hi : Continuous (fun x => (z x)⁻¹) := hz.1.inv₀ fun x => (hc.trans_le (hb x).1).ne'
  have ht := H.product hz.1 hi
  obtain ⟨B,_,h₁,h₂⟩ := ht.bound
  refine ⟨ht.terminal,bounded_integrable μ ht.terminal h₂,?_⟩
  intro S hS r hr
  filter_upwards [(ht.localize hS).eventually_lt_const hr] with n hn
  exact lt_of_le_of_lt (integral_mono ((P n).finite_cost μ).integrableOn
    (bounded_integrable μ (ht.measurable n) (h₁ n)).integrableOn
    (fun _ => trial_bound _ _ hz)) hn

theorem Weak.upper (H : Weak μ P Q) {S : Set ℝ} (hS : MeasurableSet S) :
    Upper (fun n => ∫ t in S, (P n).h t^2 ∂μ) (∫ t in S, Q.h t^2 ∂μ) := by
  obtain ⟨z,hz⟩ := detection
  exact (Majorant.envelope (fun n => (P n).finite_cost μ)
    (fun k => H.majorant (hz.1 k)) Q.sq_measurable (fun _ => sq_nonneg _)
    (fun k _ => trial_bound _ _ (hz.1 k)) (fun _ => hz.2 _ _)).bound S hS

abbrev time : Measure ℝ := volume.restrict (Ioc 0 1)

theorem in_time {r : ℝ} (hr : 0 ≤ r) :
    time.restrict (Ioc r 1) = volume.restrict (Ioc r 1) := by
  rw [time,Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_self_of_subset_left (Ioc_subset_Ioc hr le_rfl)]

theorem Weak.remaining (H : Weak time P Q) (r : ℝ) (hr : 0 ≤ r) :
    Upper (fun n => ∫ t in Ioc r 1, (P n).h t^2) (∫ t in Ioc r 1, Q.h t^2) := by
  have h := H.upper (measurableSet_Ioc (a := r) (b := 1))
  simpa only [in_time hr] using h
end RegularCapacity.Columns
end
