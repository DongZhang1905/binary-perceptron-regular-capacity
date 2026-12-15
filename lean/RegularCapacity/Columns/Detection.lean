import RegularCapacity.Columns.Countable

/-!
# One sequence of positive tests for every pair of laws
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Columns

open MeasureTheory Filter Topology Set
open Endpoint
open TopologicalSpace

def Detects (z : ℕ → ℝ → ℝ) : Prop :=
  (∀ k, ColumnAdmissible (z k)) ∧
  ∀ (μ κ : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure κ] (r : ℝ),
    overlap μ κ ^2 < r → ∃ k, trial μ κ (z k) < r

theorem detection : ∃ z, Detects z := by
  choose D hc hd using fun j => exists_countable_dense (TestsAt j)
  let S : Set (ℝ → ℝ) := {fun _ => 1} ∪ ⋃ j, testZ '' (D j)
  have hs : S.Countable := (countable_singleton _).union
    (countable_iUnion fun j => (hc j).image testZ)
  obtain ⟨z,hz⟩ := hs.exists_eq_range (show S.Nonempty from ⟨_,Or.inl rfl⟩)
  refine ⟨z,?_,?_⟩
  · intro k
    have hk : z k ∈ S := hz.symm ▸ mem_range_self k
    rcases hk with h|h
    · rw [mem_singleton_iff.mp h]; exact one_test
    obtain ⟨j,q,_,hq⟩ := mem_iUnion.mp h
    rw [← hq]
    exact (testZ_info q).1
  · intro μ κ _ _ r hr
    obtain ⟨j,q,hq⟩ := (below μ κ r).mp hr
    obtain ⟨p,hp,he⟩ := (hd j).exists_mem_open
      (isOpen_lt (continuous_trial μ κ j) (continuous_const (y := r))) ⟨q,hq⟩
    have h : testZ p ∈ S := Or.inr (mem_iUnion.mpr ⟨j,p,hp,rfl⟩)
    obtain ⟨k,hk⟩ := (show testZ p ∈ range z from hz ▸ h)
    exact ⟨k,by rw [hk]; exact he⟩
end RegularCapacity.Columns
end
