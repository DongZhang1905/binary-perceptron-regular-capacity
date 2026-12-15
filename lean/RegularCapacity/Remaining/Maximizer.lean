import RegularCapacity.Remaining.Bound
import RegularCapacity.Remaining.Closure

/-!
# Attainment given sequential compactness of column paths
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Remaining

open MeasureTheory Filter Topology Set
open Projection Columns

def ColumnCompact : Prop :=
  ∀ P : ℕ → Columns.Path, (∀ n, Full (P n)) →
    ∃ (r : ℕ → ℕ) (Q : Columns.Path), StrictMono r ∧ Converges (P ∘ r) Q

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
variable {F : Information Ω} {Z : Lp ℝ 2 μ} {b : ℕ → ℝ} {a : ℝ}

theorem test_limit (h : ColumnCompact) (ha : 0 < a) (hb : Tendsto b atTop (𝓝 a))
    (ht : ∀ n, TestR F Z (b n)) : TestR F Z a := by
  choose P hp hw using ht
  obtain ⟨r,Q,hr,hq⟩ := h P hp
  exact ⟨Q,hq.full (fun n => hp (r n)),accept_limit hq ha (hb.comp hr.tendsto_atTop)
    (fun i => hw (r i))⟩

theorem attainment (h : ColumnCompact) (hz : Standard Z)
    (hn : (loads F Z).Nonempty) : 0 < threshold F Z ∧ TestR F Z (threshold F Z) := by
  have hd := bounded F hz
  have ha : 0 < threshold F Z := hn.choose_spec.1.trans_le (le_csSup hd hn.choose_spec)
  obtain ⟨u,_,hu,hs⟩ := exists_seq_tendsto_sSup hn hd
  exact ⟨ha,test_limit h ha hu (fun i => (hs i).2)⟩
end RegularCapacity.Remaining
end
