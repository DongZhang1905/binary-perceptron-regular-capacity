import RegularCapacity.Columns.Laws
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Weak extraction on a common compact support

All test functions below are extended by clamping to the state
interval. This lets us work on the ambient real line.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Columns

open MeasureTheory Filter Topology Set
open Endpoint

theorem tight_extract {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [T2Space X] [BorelSpace X] [FirstCountableTopology (ProbabilityMeasure X)]
    {K : Set X} (hc : IsCompact K) (μ : ℕ → ProbabilityMeasure X)
    (hs : ∀ n, ∀ᵐ x ∂(μ n : Measure X), x ∈ K) :
    ∃ ν : ProbabilityMeasure X, ∃ r : ℕ → ℕ, StrictMono r ∧
      Tendsto (μ ∘ r) atTop (𝓝 ν) := by
  have ht : IsTightMeasureSet {x | ∃ ν ∈ range μ, (ν : Measure X) = x} := by
    apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
    intro ε hε
    refine ⟨K,hc,?_⟩
    rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
    exact (ae_iff.mp (hs n)).le.trans hε.le
  have h := isCompact_closure_of_isTightMeasureSet (S := range μ) ht
  obtain ⟨ν,_,r,hr,he⟩ := h.tendsto_subseq (x := μ) fun i =>
    subset_closure (mem_range_self i)
  exact ⟨ν,r,hr,he⟩

def cut (l r x : ℝ) := max l (min r x)

theorem cut_cont (l r : ℝ) : Continuous (cut l r) := by unfold cut; fun_prop

theorem cut_range {l r : ℝ} (h : l ≤ r) (x : ℝ) : cut l r x ∈ Icc l r :=
  clip_range h x

theorem cut_eq {l r x : ℝ} (h : x ∈ Icc l r) : cut l r x = x := by
  rw [cut,min_eq_right h.2,max_eq_right h.1]

def clamp (μ : Measure ℝ) [IsProbabilityMeasure μ] : Law where
  μ := μ.map (cut (-1) 1)
  probability := ⟨by rw [Measure.map_apply (cut_cont _ _).measurable
    MeasurableSet.univ,preimage_univ,measure_univ]⟩
  support := (ae_map_iff (cut_cont _ _).measurable.aemeasurable measurableSet_Icc).mpr
    (Eventually.of_forall (cut_range (by norm_num)))

theorem clamp_eval (μ : Measure ℝ) [IsProbabilityMeasure μ] {f : ℝ → ℝ} (hf : Continuous f) :
    (clamp μ).eval f = ∫ x, f (cut (-1) 1 x) ∂μ :=
  integral_map (cut_cont _ _).measurable.aemeasurable hf.measurable.aestronglyMeasurable
end RegularCapacity.Columns
end
