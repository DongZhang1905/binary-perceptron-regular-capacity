import RegularCapacity.Columns.Overlap
import RegularCapacity.Endpoint.CommonTests

/-!
# Countable continuous tests for the affinity

At each bounded test level, a strict upper test for the squared
affinity persists on a relatively open set of tests. Thus one
countable family works for all pairs of finite measures.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Columns

open MeasureTheory Filter Topology Set
open Endpoint
open TopologicalSpace

variable (μ κ : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure κ]

theorem continuous_trial (j : ℕ) :
    Continuous (fun q : TestsAt j => trial μ κ (testZ q)) := by
  have hp := inv_pos.mpr (testCap_pos j)
  have h (q : TestsAt j) (x : ℝ) := hp.trans_le ((testZ_info q).2 x).1
  apply Continuous.mul
  · apply integral_continuous (integrable_const (testCap j))
    · exact fun q => (testZ_info q).1.1.measurable.aestronglyMeasurable
    · exact testZ_cont j
    · intro q x
      rw [abs_of_pos (h q x)]
      exact ((testZ_info q).2 x).2
  · apply integral_continuous (integrable_const ((testCap j)⁻¹)⁻¹)
    · exact fun q => (testZ_info q).1.1.measurable.inv.aestronglyMeasurable
    · exact fun x => (testZ_cont j x).inv₀ (fun q => (h q x).ne')
    · intro q x
      rw [abs_inv,abs_of_pos (h q x)]
      simpa only [one_div] using one_div_le_one_div_of_le hp ((testZ_info q).2 x).1

theorem below (r : ℝ) : (overlap μ κ)^2 < r ↔
    ∃ j, ∃ q : TestsAt j, trial μ κ (testZ q) < r := by
  constructor
  · intro hr
    by_contra! hn
    apply hr.not_ge
    apply (formula μ κ).2
    rintro _ ⟨z,hz,rfl⟩
    have h0 : HasCompactSupport (fun _ : ℝ => (0:ℝ)) := by simp [HasCompactSupport]
    have hd : RowAdmissible (fun _ => 0) := ⟨continuous_const,h0,fun _ => le_rfl⟩
    obtain ⟨j,hj⟩ := covers_tests continuous_const h0 hd hz
    exact hn j ⟨_,hj⟩
  · rintro ⟨j,q,h⟩
    exact (trial_bound μ κ (testZ_info q).1).trans_lt h

theorem measurable_test_union {X S : Type*} [TopologicalSpace X] [SeparableSpace X]
    [MeasurableSpace S] {f : S → X → ℝ}
    (hc : ∀ s, Continuous (f s)) (hm : ∀ x, Measurable fun s => f s x) (r : ℝ) :
    MeasurableSet {s | ∃ x, f s x < r} := by
  obtain ⟨D,hD,hd⟩ := exists_countable_dense X
  have he : {s | ∃ x, f s x < r} = ⋃ x ∈ D, {s | f s x < r} := by
    ext s
    simp only [mem_ofPred_eq,mem_iUnion]
    constructor
    · intro h
      obtain ⟨x,hx,he⟩ := hd.exists_mem_open (isOpen_lt (hc s) continuous_const) h
      exact ⟨x,hx,he⟩
    · rintro ⟨x,_,hx⟩
      exact ⟨x,hx⟩
  rw [he]
  exact MeasurableSet.biUnion hD fun x _ => measurableSet_lt (hm x) measurable_const
end RegularCapacity.Columns
end
