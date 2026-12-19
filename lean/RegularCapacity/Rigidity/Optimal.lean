import RegularCapacity.Rigidity.Lift
import RegularCapacity.Rigidity.Reveal
import RegularCapacity.Connector.Duality

/-!
# An optimal Gaussian martingale has no residual randomness
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Rigidity

open MeasureTheory Filter Topology Set
open Columns Flow Connector
open Smoothing (normal)
open scoped Real
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X G Y W : Ω → ℝ} {M N : Law} {F : Signal}

theorem rotate_score (h : Joint μ X G Y M N) (hf : Predicts μ X G Y F)
    (a b : ℝ) :
    Cov (bias μ (error X G Y F)) (move G a b) (Y ∘ Prod.fst) =
      a * Cov μ G Y + b * Cov (bias μ (error X G Y F)) Prod.snd (Y ∘ Prod.fst) := by
  let ν := bias μ (error X G Y F)
  have ho := original (residual h F)
  have hg : Integrable (fun z => G z.1 * Y z.1) ν :=
    (ho.integrable_comp h.cost.aestronglyMeasurable).2 h.cost
  have hj : MeasurePreserving Prod.snd ν normal :=
    (measurePreserving_snd (μ := base M) (ν := normal)).comp (independence h hf)
  have hi : Integrable Prod.snd ν :=
    (hj.integrable_comp measurable_id.aestronglyMeasurable).2 Smoothing.first
  have hk : Integrable (fun z => z.2 * Y z.1) ν := hi.mul_bdd
    (h.last.measurable.comp ho.measurable).aestronglyMeasurable
    (ho.quasiMeasurePreserving.ae h.last.bound)
  simp only [Cov,move,Function.comp_apply,add_mul,mul_assoc]
  rw [integral_add (hg.const_mul a) (hk.const_mul b),integral_const_mul,
    integral_const_mul,Polarization.pull ho h.cost.aestronglyMeasurable]

open Retiming
variable {u v : ℝ} {P : Columns.Path}

theorem deterministic (h : Joint μ X G Y (P.state u) (P.state v))
    (hs : Stationary P u v) (huv : u < v) (hc : mass P u v ≤ Cov μ G Y) :
    ∃ F : Signal, Predicts μ X G Y F ∧ Y =ᵐ[μ] F.f ∘ pair X G := by
  obtain ⟨F,hf⟩ := h.signal
  refine ⟨F,hf,vanishes h hf (normal_direction (c := Cov μ G Y) ?_)⟩
  have := probability (residual h F)
  intro a b hab
  rw [← rotate_score h hf]
  exact (le_abs_self _).trans (((tilted h hf hab).reverse hs huv).trans hc)

end RegularCapacity.Rigidity
end
