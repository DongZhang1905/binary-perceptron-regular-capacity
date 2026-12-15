import RegularCapacity.Polarization.Representative

/-!
# An everywhere nonnegative, nondecreasing, 1-Lipschitz payoff
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Polarization

open MeasureTheory Filter Topology Set
open Bridge Remaining
open ProbabilityTheory Projection RegularCapacity.Positive
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}
variable {B : NNReal → Ω → ℝ}
open Brownian Tightness
variable (H : IsPreBrownianReal B μ) {s t r : NNReal}
variable [IsProbabilityMeasure μ] {P : Columns.Path} {D : Lp ℝ 2 μ}
variable {q : NNReal}

theorem extend {I : Type*} [Nonempty I] {X U : I → ℝ} (hn : ∀ i, 0 ≤ U i)
    (h : ∀ i j, U i ≤ U j+max 0 (X i-X j)) :
    ∃ F : ℝ → ℝ, (∀ x, 0 ≤ F x) ∧ Monotone F ∧ LipschitzWith 1 F ∧ ∀ i, F (X i) = U i := by
  let f := fun (x : ℝ) i => U i + max 0 (x-X i)
  let F := fun x => ⨅ i, f x i
  have hb (x : ℝ) : BddBelow (range (f x)) := by
    refine ⟨0,?_⟩
    rintro _ ⟨i,rfl⟩
    exact add_nonneg (hn i) (le_max_left _ _)
  have ht (x y : ℝ) : F x - max 0 (x-y) ≤ F y := by
    apply le_ciInf
    intro i
    have hh : F x ≤ U i+max 0 (x-X i) := ciInf_le (hb x) i
    change _ ≤ U i+max 0 (y-X i)
    grind
  refine ⟨F,fun x => le_ciInf fun i => add_nonneg (hn i) (le_max_left _ _),?_,?_,?_⟩
  · intro x y hxy
    simpa [max_eq_left (sub_nonpos.2 hxy)] using ht x y
  · apply lipschitzWith_iff_dist_le_mul.2
    intro x y
    rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul,abs_le]
    have h₁ := ht x y
    have h₂ := ht y x
    have h₃ := le_abs_self (x-y)
    have h₄ := neg_le_abs (x-y)
    grind
  · intro i
    apply le_antisymm
    · have h' := ciInf_le (hb (X i)) i
      simpa [f,F] using h'
    exact le_ciInf (h i)

/-- This conclusion holds at any endpoint of initial strict slack.
It does not require a variational derivative or a martingale
representation for the correction. -/
theorem shape (hq : 0 < q) (hq₁ : q ≤ 1) (hd : Optimum (natural H) (endpoint H) P D)
    (hs : ∀ u ∈ Ico 0 (q:ℝ), row H D u < capacityAt P.h u) :
    ∃ U : ℝ → ℝ, (∀ x, 0 ≤ U x) ∧ Monotone U ∧ LipschitzWith 1 U ∧
      ∀ᵐ ω ∂μ, B q ω + (filtration H).predict q D ω = U (B q ω) := by
  let A := fun ω => obs H q ω + (filtration H).predict q D ω
  have hp : ∀ᵐ w ∂μ.prod μ, slope (obs H q w.1) (obs H q w.2)
      (A w.1-obs H q w.1) (A w.2-obs H q w.2) := by
    simpa only [A,add_sub_cancel_left] using pairs_end H hq hq₁ hd hs
  obtain ⟨S,hS,hn,hu⟩ := conull hq ((motion H).hasLaw_eval q) (U := A)
    (payoff_nonneg H hd hq₁) hp
  have : Nonempty S := (show S.Nonempty from hS.exists).to_subtype
  obtain ⟨F,h₁,h₂,h₃,h₄⟩ := extend (I := S) (X := fun i => obs H q i) (U := fun i => A i)
    (fun i => hn i i.property) (fun i j => hu i i.property j j.property)
  refine ⟨F,h₁,h₂,h₃,?_⟩
  filter_upwards [obs_eq H q,hS] with ω hw hi
  rw [hw]
  exact (h₄ ⟨ω,hi⟩).symm

end RegularCapacity.Polarization
end
