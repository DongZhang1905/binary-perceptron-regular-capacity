import RegularCapacity.Obstruction.Experiment

/-!
# Measurability of the signing and minimum-cost events
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Obstruction

open Matrix MeasureTheory Filter Topology
open Spectral

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {m n L : ℝ} {A B : Matrix ι κ ℝ} {x y : κ → ℝ}
open Endpoint Set

variable {Ω : Type*} [MeasurableSpace Ω] {D : Ω → Matrix ι κ ℝ} {F : Ω → κ → ℝ}

omit [Fintype κ] in
theorem all_signings (x : κ → ℝ) :
    (∃ s, x = signing s) ↔ ∀ j, |x j| = 1 := by
  constructor
  · rintro ⟨s,rfl⟩
    exact abs_signing _
  · intro h
    refine ⟨fun j => decide (0 ≤ x j),funext fun j => ?_⟩
    simp only [signing,decide_eq_true_eq]
    split
    · exact (abs_of_nonneg ‹_›).symm.trans (h j)
    · have ht := (abs_of_neg (lt_of_not_ge ‹_›)).symm.trans (h j)
      linarith

theorem measurable_gap (hf : ∀ j, Measurable (fun ω => F ω j)) (x : κ → ℝ) :
    Measurable (fun ω => gap (F ω) x) := by
  unfold gap length energy
  apply Measurable.sqrt
  apply Finset.measurable_fun_sum
  exact fun j _ => ((hf j).sub measurable_const).pow_const 2

theorem measurable_violation (h : ∀ i j, Measurable (fun ω => D ω i j))
    (m : ℝ) (x : κ → ℝ) : Measurable (fun ω => violation m (D ω *ᵥ x)) := by
  unfold violation
  apply Measurable.div_const
  refine Finset.measurable_fun_sum _ fun i _ => ?_
  unfold negative
  apply measurable_const.max
  apply Measurable.neg
  exact Finset.measurable_fun_sum _ fun j _ => (h i j).mul measurable_const

def near (m n η d : ℝ) (A : Matrix ι κ ℝ) (x : κ → ℝ) :=
  ∃ s, gap x (signing s) ≤ η*√n ∧ violation m (A *ᵥ signing s) ≤ d

theorem measurable_near (h : ∀ i j, Measurable (fun ω => D ω i j))
    (hf : ∀ j, Measurable (fun ω => F ω j)) (m n η d : ℝ) :
    MeasurableSet {ω | near m n η d (D ω) (F ω)} := by
  classical
  rw [show {ω | near m n η d (D ω) (F ω)} =
      ⋃ s, {ω | gap (F ω) (signing s) ≤ η*√n ∧ violation m (D ω *ᵥ signing s) ≤ d}
      from ofPred_exists _]
  apply MeasurableSet.iUnion
  intro s
  rw [ofPred_and]
  exact (measurableSet_le (measurable_gap hf _) measurable_const).inter
    (measurableSet_le (measurable_violation h _ _) measurable_const)

theorem measurable_cost_le (h : ∀ i j, Measurable (fun ω => D ω i j))
    (hf : ∀ j, Measurable (fun ω => F ω j)) (m n t : ℝ) :
    MeasurableSet {ω | cost m n (D ω) (F ω) ≤ t} := by
  classical
  have he : {ω | cost m n (D ω) (F ω) ≤ t} = ⋃ s, {ω | score m n (D ω) (F ω) s ≤ t} := by
    ext ω
    simp only [mem_ofPred_eq,mem_iUnion]
    constructor
    · intro ha
      obtain ⟨s,hs⟩ := exists_signing m n (D ω) (F ω)
      exact ⟨s,hs ▸ ha⟩
    · rintro ⟨s,hs⟩
      exact (cost_le _ _ _ _ _).trans hs
  rw [he]
  exact MeasurableSet.iUnion fun s => measurableSet_le
    (((measurable_gap hf _).div_const _).add (measurable_violation h _ _)) measurable_const

end RegularCapacity.Obstruction
end
