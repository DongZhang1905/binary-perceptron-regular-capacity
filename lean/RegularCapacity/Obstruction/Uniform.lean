import RegularCapacity.Obstruction.Experiment

/-!
# A uniform gap from a sequential obstruction
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Obstruction

open Matrix MeasureTheory Filter Topology
open Spectral

variable {C : Experiment → Prop} {a : ℝ}

/-- Use one small constant for the cost, aspect error and normalized slope.
An arbitrary choice of concentration center suffices. -/
theorem centers_away (ha : 0 < a) (h : Excluded C a) :
    ∃ b : ℝ, 0 < b ∧ b ≤ a/2 ∧ ∃ N : ℕ, ∀ e, C e → N ≤ e.n →
      |e.aspect-a| ≤ b → e.ratio ≤ b →
      ∀ c, Centered e.μ e.rawCost e.width c → 4*b < c := by
  by_contra! hf
  let δ (i : ℕ) := min (1/((i:ℝ)+1)) (a/2)
  have hp (i) : 0 < δ i := by unfold δ; positivity
  have ht : Tendsto δ atTop (𝓝 0) := by
    have he := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).min
      (tendsto_const_nhds (x := a/2))
    rwa [min_eq_left (by positivity : 0 ≤ a/2)] at he
  choose X hC hn hr hl c hc hle using fun i => hf (δ i) (hp i) (min_le_right _ _) i
  have hg : Regime C a X := by
    refine ⟨hC,tendsto_atTop_mono hn tendsto_natCast_atTop_atTop,?_,?_⟩
    · apply tendsto_iff_norm_sub_tendsto_zero.2
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
        (fun _ => norm_nonneg _) (fun i => by rw [Real.norm_eq_abs]; exact hr i)
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
        (fun i => (X i).ratio_nonneg) hl
  have hw : Tendsto (fun i => (X i).width) atTop (𝓝 0) :=
    scale_zero (m := fun i => (X i).m) (L := fun i => (X i).L) ha
      (fun i => (X i).n_pos) hg.grows hg.aspect hg.slow
  have hd : Tendsto (fun i => 4*δ i) atTop (𝓝 0) := by simpa using ht.const_mul 4
  exact h X hg (centered_small hc hle hd hw (fun i => (X i).shrink))

end RegularCapacity.Obstruction
end
