import RegularCapacity.Gaussian.Concentration
import RegularCapacity.Obstruction.Upper

/-!
# Exponential exclusion for normalized Gaussian designs given the endpoint lifts
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Gaussian

open MeasureTheory Filter Topology Set
open ProbabilityTheory Spectral Obstruction Remaining RegularCapacity.Positive

universe u v f

def design (e : Experiment.{u}) := Entries e.μ e.D e.n

theorem concentrated (e : Experiment.{u}) (h : design e) : Concentration e.μ e.D e.n :=
  Entries.concentration h e.n_pos

variable {S : Type f} [MeasurableSpace S] {μ₀ : Measure S} [IsProbabilityMeasure μ₀]
variable {B : NNReal → S → ℝ} {a : ℝ}

theorem exclusion (H : IsPreBrownianReal B μ₀)
    (ha : threshold (natural H) (endpoint H) < a)
    (hl : Lifts design.{u} (natural H) (endpoint H) a) :
    ∃ b > 0, ∀ L : ℝ, ∃ d > 0, ∃ N : ℕ, ∀ T : Trial.{u,v}, design T.e →
      N ≤ T.e.n → |T.e.aspect-a| ≤ b → T.e.L ≤ L →
      T.chance b b ≤ Real.exp (-(d*T.e.n)) := by
  obtain ⟨b,hb,h⟩ := above_threshold.{u,v} H ha hl concentrated
  refine ⟨b,hb,fun L => ?_⟩
  obtain ⟨d,hd,N,hN⟩ := h L
  exact ⟨d,hd,N,fun T he => hN T (fun _ => he)⟩

theorem upper (H : IsPreBrownianReal B μ₀) (A : Set ℝ)
    (hl : ∀ a ∈ A, threshold (natural H) (endpoint H) < a →
      Lifts design.{u} (natural H) (endpoint H) a)
    (hw : ∀ a ∈ A, Witnessed.{u,v} design a) :
    sSup A ≤ threshold (natural H) (endpoint H) :=
  upper_bound H A hl concentrated hw

end RegularCapacity.Gaussian
end
