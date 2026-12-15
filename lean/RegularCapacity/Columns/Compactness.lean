import RegularCapacity.Columns.StateLimit
import RegularCapacity.Remaining.Maximizer

/-!
# Sequential compactness and attainment at positive load

The state path is extended to all real times by clamping time to
the unit interval. Its weak continuity follows from the primitive
in the equation and uniform approximation of continuous tests.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Columns

open MeasureTheory Filter Topology Set
open Endpoint
open Remaining Projection

theorem RateLimit.path {P : ℕ → Path} {K : ℝ → Law}
    (H : RateLimit P K) (hp : ∀ n, Full (P n)) :
    ∃ Q : Path, Converges P Q := by
  choose M hm ht using fun s => H.state hp (cut_range zero_le_one s)
  have hc (f : ℝ → ℝ) (hf : Continuous f) :
      Continuous fun t => (M t).eval f := by
    apply continuous_iff_continuousAt.mpr
    intro x
    apply extend_tests (M := M) (N := M x) _ hf
    intro T
    have he : (fun t => (M t).eval T.f) = prescribed K T ∘ cut 0 1 :=
      funext fun t => hm t T
    have h := (H.continuous T).comp_continuous (cut_cont 0 1) (cut_range zero_le_one)
    rw [he,hm]
    exact h.continuousAt
  refine ⟨⟨M,K,hc,H.measurable⟩,?_,H.rate⟩
  intro t h f hf
  simpa only [cut_eq h] using ht t f hf

theorem sequential : ColumnCompact := by
  intro P hp
  obtain ⟨r,K,hr,h⟩ := rate_subsequence P
  obtain ⟨Q,hQ⟩ := h.path (fun n => hp (r n))
  exact ⟨r,Q,hr,hQ⟩

end RegularCapacity.Columns

namespace RegularCapacity.Remaining
open MeasureTheory Projection

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
variable {F : Information Ω} {Z : Lp ℝ 2 μ} {b : ℕ → ℝ} {a : ℝ}

theorem closed_positive (ha : 0 < a)
    (hb : Filter.Tendsto b Filter.atTop (nhds a)) (h : ∀ n, TestR F Z (b n)) :
    TestR F Z a := test_limit Columns.sequential ha hb h

theorem maximizer (hz : Standard Z) (hn : (loads F Z).Nonempty) :
    0 < threshold F Z ∧ TestR F Z (threshold F Z) :=
  attainment Columns.sequential hz hn
end RegularCapacity.Remaining
end
