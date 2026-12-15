import RegularCapacity.Connector.Predict

/-!
# The row mean of the conditional payoff and invariance of its score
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

theorem pull_set {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ν : Measure α} {ρ : Measure β} {A : α → β} (ha : MeasurePreserving A ν ρ)
    {S : Set β} (hs : MeasurableSet S) {p : β → ℝ} (hm : Measurable p) :
    (∫ z in S, p z ∂ρ) = ∫ ω in A ⁻¹' S, p (A ω) ∂ν := by
  rw [← ha.map_eq,setIntegral_map hs hm.aestronglyMeasurable ha.measurable.aemeasurable]

theorem set_condition {Z : Ω → ℝ} {α : Type*} [MeasurableSpace α] {A : Ω → α}
    (ha : Measurable A) (hi : Integrable Y μ) (he : μ[Y | info A] =ᵐ[μ] Z)
    {S : Set α} (hs : MeasurableSet S) :
    (∫ ω in A ⁻¹' S, Z ω ∂μ) = ∫ ω in A ⁻¹' S, Y ω ∂μ := by
  have hn : MeasurableSet[info A] (A ⁻¹' S) := ⟨S,hs,rfl⟩
  exact (integral_congr_ae (ae_restrict_of_ae he.symm)).trans
    (setIntegral_condExp ha.comap_le hi hn)

theorem Joint.row_mean (h : Joint μ X G Y M N) (hf : Predicts μ X G Y F) :
    ∀ᵐ x ∂M.μ, (∫ g, F.f (x,g) ∂normal) = x := by
  have hi : Integrable F.f (M.μ.prod normal) := integ F.measurable F.bound
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ id hi.integral_prod_left
    (M.integrable continuous_id) ?_
  intro S hs _
  have hb : MeasurableSet (S ×ˢ (univ : Set ℝ)) := hs.prod MeasurableSet.univ
  have he := set_condition h.input.measurable h.last.int hf hb
  have hp : pair X G ⁻¹' (S ×ˢ (univ : Set ℝ)) = X ⁻¹' S := by
    ext; simp [pair]
  calc
    _ = ∫ z in S ×ˢ (univ : Set ℝ), F.f z ∂base M := by
      rw [base,setIntegral_prod _ hi.integrableOn]
      simp only [setIntegral_univ]
    _ = ∫ ω in X ⁻¹' S, Y ω ∂μ := by rw [pull_set h.input hb F.measurable,← hp]; exact he
    _ = _ := by
      rw [pull_set h.left hs measurable_id]
      exact (set_condition h.left.measurable h.last.int h.condition hs).symm

theorem Joint.score_eq (h : Joint μ X G Y M N) (hf : Predicts μ X G Y F) :
    score M F = Cov μ G Y := by
  have he := predict h.input.measurable h.last hf (p := Prod.snd) measurable_snd h.integrable
  exact (Polarization.pull h.input (score_int M F).aestronglyMeasurable).symm.trans he.symm

end RegularCapacity.Connector
end
