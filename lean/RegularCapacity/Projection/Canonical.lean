import RegularCapacity.Projection.Conditional

/-!
# The two projection inequalities on a canonical probability space

A measure-preserving map records the Brownian observation. The row
and source covariances are inputs through Representation. The adjoint
produces a single correction on the observation space, simultaneously
for all prediction times.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Projection

open MeasureTheory Filter Topology

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
variable {μ : Measure Ω} {ν : Measure Ξ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
variable {m : Measure ℝ} [IsFiniteMeasure m]

def cost (C : Clock m) (b v : ℝ → Lp ℝ 2 ν) (x : ℝ) :=
  (∫ ω, (b x ω)^2 ∂ν)/C.P x + (∫ ω, (max 0 (√(C.Q x)-v x ω))^2 ∂ν)/C.p x

theorem project_row {f : Ξ → Ω} (hf : MeasurePreserving f ν μ)
    (F : Information Ω) (C : Clock m) (Y U : Lp ℝ 2 ν) (Z : Lp ℝ 2 μ)
    (b v : ℝ → Lp ℝ 2 ν)
    (h : Representation C (F.past μ) (observation hf) (Y-U) (unit ν) Z b (response C v))
    (hb : ∀ᵐ x ∂m, C.P x = 0 → ∀ᵐ ω ∂ν, b x ω = 0)
    (hv : ∀ᵐ x ∂m, C.p x = 0 → ∀ᵐ ω ∂ν, √(C.Q x) ≤ v x ω)
    (hi : Integrable (cost C b v) m) :
    ∃ D : Lp ℝ 2 μ,
      (∫ ω, D ω^2 ∂μ) ≤ (∫ x, cost C b v x ∂m) ∧
      (∀ r, (∫ ω, (D ω-(μ[D | F.sigma r]) ω)^2 ∂μ) ≤
        ∫ x in {x | r < C.t x}, cost C b v x ∂m) ∧
      deficit (Z+D) ≤ deficit Y + ∫ ξ, |U ξ| ∂ν := by
  have ha := admissible b v hb hv hi
  let D := correction (observation hf) (Y-U) Z
  have ht := h.project ha
  dsimp only at ht
  simp only [price_eq] at ht
  refine ⟨D,?_,?_,(correction_deficit hf (Y-U) Z).trans (shift_deficit Y U)⟩
  · rw [← norm_sq]
    exact ht.1
  · intro r
    rw [← F.residual_sq]
    exact ht.2 r

end RegularCapacity.Projection
end
