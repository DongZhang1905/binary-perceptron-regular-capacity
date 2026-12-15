import RegularCapacity.Obstruction.Bracket
import RegularCapacity.Obstruction.Events
import Mathlib.Probability.IdentDistrib

/-!
# Matching the endpoint law and vanishing normalized brackets
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Obstruction

open Matrix MeasureTheory Filter Topology
open Spectral

open ProbabilityTheory Remaining

namespace Experiment

variable (e : Experiment)

abbrev Mat := Matrix (Fin e.rows) (Fin e.cols) ℝ
abbrev Diff := Matrix (Fin e.cols) (Fin e.rows × Fin e.cols) ℝ

def endpointPrice (X : e.Mat) := cost e.m e.n X (clip (e.F X))

theorem price_set (ε : ℝ) : MeasurableSet {X | |e.endpointPrice X| ≤ ε} := by
  have he (X : e.Mat) : |e.endpointPrice X| = e.endpointPrice X :=
    abs_of_nonneg (cost_nonneg e.m_pos _ _ _)
  simp only [he]
  exact measurable_cost_le (Ω := e.Mat) (D := (id : e.Mat → e.Mat)) (F := fun X => clip (e.F X))
    (fun i j => (continuous_id.matrix_elem i j).measurable) (fun j => (continuous_output
      (clip_lipschitz e.lip) j).measurable) _ _ _

theorem transfer {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : Ω → e.Mat} (h : IdentDistrib e.D Y e.μ μ) (ε : ℝ) :
    risk e.μ (fun ω => |e.clippedCost ω| ≤ ε) =
      risk μ (fun ω => |e.endpointPrice (Y ω)| ≤ ε) :=
  congrArg ENNReal.toReal (h.measure_mem_eq (e.price_set ε).compl)

end Experiment

variable {X : ℕ → Experiment} {Ω : ℕ → Type*} [∀ i, MeasurableSpace (Ω i)]
variable {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]

theorem bracket_small {a : ℝ} {C : Experiment → Prop} (h : Regime C a X)
    {V : ∀ i, Ω i → ℝ → (X i).Diff}
    (hV : ∀ i, ∀ᵐ ω ∂μ i, Controlled (V i ω) (X i).L) :
    Small μ (fun i ω => bracket (V i ω)/(X i).n) := by
  intro ε hε
  have ht : Tendsto (fun i => (X i).ratio^2) atTop (𝓝 0) := by simpa using h.slow.pow 2
  apply tendsto_const_nhds.congr'
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with i hi
  symm
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).2 (ae_iff.1 ((hV i).mono fun ω hω =>
    (scaled_bracket (X i).n_pos hω).trans hi.le))

omit [∀ i, IsProbabilityMeasure (μ i)] in
theorem cost_small {Y : ∀ i, Ω i → (X i).Mat} (h : ∀ i, IdentDistrib (X i).D (Y i) (X i).μ (μ i))
    (hs : Small (fun i => (X i).μ) (fun i => (X i).clippedCost)) :
    Small μ (fun i ω => (X i).endpointPrice (Y i ω)) :=
  fun ε hε => (hs ε hε).congr' (.of_forall fun i => (X i).transfer (h i) ε)

end RegularCapacity.Obstruction
end
