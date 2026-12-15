import RegularCapacity.Columns.Tightness

/-!
# Sequential compactness of individual column laws
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Columns

open MeasureTheory Filter Topology Set
open Endpoint
open BoundedContinuousFunction

theorem cutoff_test {f : ℝ → ℝ} (hf : Continuous f) (l r : ℝ) (hl : l ≤ r) :
    ∃ g : BoundedContinuousFunction ℝ ℝ, ∀ x, g x = f (cut l r x) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := l) (b := r)).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨mkOfBound ⟨_,hf.comp (cut_cont l r)⟩ (C+C) ?_,fun _ => rfl⟩
  intro x y
  exact (dist_le_norm_add_norm _ _).trans
    (add_le_add (hC _ (cut_range hl x)) (hC _ (cut_range hl y)))

def Law.prob (M : Law) : ProbabilityMeasure ℝ := ⟨M.μ,M.probability⟩

theorem Law.extract (P : ℕ → Law) :
    ∃ (Q : Law) (r : ℕ → ℕ), StrictMono r ∧
    ∀ f, Continuous f → Tendsto (fun n => (P (r n)).eval f) atTop (𝓝 (Q.eval f)) := by
  obtain ⟨ν,r,hr,ht⟩ := tight_extract isCompact_Icc (fun n => (P n).prob)
    (fun n => (P n).support)
  refine ⟨clamp (ν : Measure ℝ),r,hr,?_⟩
  intro f hf
  obtain ⟨g,hg⟩ := cutoff_test hf (-1) 1 (by norm_num)
  rw [clamp_eval _ hf]
  simp_rw [← hg]
  apply (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht g).congr
  intro n
  apply integral_congr_ae
  filter_upwards [(P (r n)).support] with x hx
  exact (hg x).trans (congrArg f (cut_eq hx))
end RegularCapacity.Columns
end
