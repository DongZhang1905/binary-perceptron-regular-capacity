import RegularCapacity.GaussianPath.Reduction

/-!
# Exponential exclusion above the Brownian value given empirical extraction
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open ProbabilityTheory Obstruction Matrix Spectral Remaining Projection
open scoped Real
universe u v f
variable {S : Type f} [MeasurableSpace S] {μ₀ : Measure S}
variable {F : Information S} {Z : Lp ℝ 2 μ₀} {a : ℝ}
variable {X : ℕ → Experiment.{u}}

theorem excluded (ha : Canonical.value < a) (he : Extraction.{u,0} Canonical.past Canonical.Z a) :
    Excluded Gaussian.design.{u} a := by
  have h₀ := Canonical.maximum.1.1.trans ha
  exact exclude h₀ (mt (Canonical.feasible_iff h₀).mp (not_le_of_gt ha)) he

theorem exponential (ha : Canonical.value < a)
    (he : Extraction.{u,0} Canonical.past Canonical.Z a) :
    ∃ b > 0, ∀ L : ℝ, ∃ d > 0, ∃ N : ℕ, ∀ T : Trial.{u,v}, Gaussian.design T.e →
      N ≤ T.e.n → |T.e.aspect-a| ≤ b → T.e.L ≤ L →
      T.chance b b ≤ Real.exp (-(d*T.e.n)) := by
  obtain ⟨b,hb,h⟩ := obstruction.{u,v} (Canonical.maximum.1.1.trans ha)
    (excluded ha he) Gaussian.concentrated
  refine ⟨b,hb,fun L => ?_⟩
  obtain ⟨d,hd,N,hN⟩ := h L
  exact ⟨d,hd,N,fun T hD => hN T (fun _ => hD)⟩

theorem upper (A : Set ℝ)
    (he : ∀ a ∈ A, Canonical.value < a → Extraction.{u,0} Canonical.past Canonical.Z a)
    (hw : ∀ a ∈ A, Witnessed.{u,v} Gaussian.design a) :
    sSup A ≤ Canonical.value := by
  apply Real.sSup_le _ Canonical.maximum.1.1.le
  intro a ha
  by_contra! h
  exact no_witness (Canonical.maximum.1.1.trans h) (excluded h (he a ha h))
    Gaussian.concentrated (hw a ha)

end RegularCapacity.GaussianPath
end
