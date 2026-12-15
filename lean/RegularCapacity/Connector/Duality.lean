import RegularCapacity.Connector.Terminal
import RegularCapacity.Connector.Length

/-!
# The exact static value on stationary intervals
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Connector

open MeasureTheory Filter Topology Set
open Columns Flow
open Smoothing (normal)
open scoped Real
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X G Y : Ω → ℝ} {M N : Law} {F : Signal} {p : ℝ → ℝ}
variable {s t C : ℝ} {q : ℝ × ℝ → ℝ}

open Retiming
variable {a b : ℝ} {P : Columns.Path}

theorem Joint.reverse (h : Joint μ X G Y (P.state a) (P.state b))
    (hp : Stationary P a b) (hab : a < b) : |Cov μ G Y| ≤ mass P a b := by
  obtain ⟨F,hf⟩ := h.signal
  rw [← h.score_eq hf]
  have ht : Tendsto (fun s => s * |score (P.state a) F|) (𝓝[<] (1:ℝ))
      (𝓝 |score (P.state a) F|) := by
    have hx : Tendsto (fun s : ℝ => s) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
    simpa only [one_mul] using hx.mul_const |score (P.state a) F|
  refine le_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)]
    with s hs hs'
  have hi : s ∈ Ico (0:ℝ) 1 := ⟨hs'.le,hs⟩
  exact completion hi (Flow.arc _ _ hi) (fun _ h' => (Flow.initial _ _ hi (h.row_mean hf) h').symm)
    (h.step hf hi) (fun _ => Flow.lower _ _ hi) hp hab

def scores (M N : Law) : Set ℝ :=
  {c | ∃ ρ : Measure Static.Triple, IsProbabilityMeasure ρ ∧
    Joint ρ Static.start (fun z => z.1.2) Prod.snd M N ∧
      Cov ρ (fun z => z.1.2) Prod.snd = c}

theorem maximum (hp : Full P) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hs : Stationary P a b) :
    IsGreatest (scores (P.state a) (P.state b)) (mass P a b) := by
  have hu (c) (hc : c ∈ scores (P.state a) (P.state b)) : c ≤ mass P a b := by
    obtain ⟨ρ,hρ,h,rfl⟩ := hc
    exact (le_abs_self _).trans (h.reverse hs hab)
  obtain ⟨ρ,hρ,h,hc⟩ := exists_joint hp ha hab hb
  exact ⟨⟨ρ,hρ,h,le_antisymm (hu _ ⟨ρ,hρ,h,rfl⟩) hc⟩,fun c => hu c⟩

end RegularCapacity.Connector
end
