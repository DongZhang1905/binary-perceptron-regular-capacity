import RegularCapacity.Rigidity.Independence
import RegularCapacity.Connector.Rotation

/-!
# Preserving the martingale constraint and the input law under a tilt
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

theorem condition_pull {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {f : α → Ω} (hp : MeasurePreserving f ν μ)
    (hx : Bounded μ X) (hy : Bounded μ Y) (he : μ[Y | info X] =ᵐ[μ] X) :
    ν[Y ∘ f | info (X ∘ f)] =ᵐ[ν] X ∘ f := by
  have hm := hx.measurable.comp hp.measurable
  have hi := (hp.integrable_comp hx.measurable.aestronglyMeasurable).2 hx.int
  have hj := (hp.integrable_comp hy.measurable.aestronglyMeasurable).2 hy.int
  have hg : Measurable[info (X ∘ f)] (X ∘ f) := measurable_iff_comap_le.mpr le_rfl
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm.comap_le hj (fun _ _ _ => hi.integrableOn)
    ?_ hg.stronglyMeasurable.aestronglyMeasurable
  rintro _ ⟨S,hs,rfl⟩ _
  exact (pull_set hp (hx.measurable hs) hx.measurable).symm.trans
    ((set_condition hx.measurable hy.int he hs).trans (pull_set hp (hx.measurable hs) hy.measurable))

def move (G : Ω → ℝ) (a b : ℝ) (z : Ω × ℝ) := a * G z.1 + b * z.2

theorem tilted (h : Joint μ X G Y M N) (hf : Predicts μ X G Y F)
    {a b : ℝ} (he : a^2 + b^2 = 1) :
    Joint (bias μ (error X G Y F)) (X ∘ Prod.fst) (move G a b) (Y ∘ Prod.fst) M N := by
  have hw := residual h F
  have := probability hw
  have ho := original hw
  refine ⟨?_, h.output.comp ho, condition_pull ho h.first h.last h.condition⟩
  have ha := measurePreserving_prodAssoc M.μ normal normal
  have hr := (MeasurePreserving.id M.μ).prod (orthogonal he)
  exact measurePreserving_fst.comp (ha.symm.comp (hr.comp (ha.comp (independence h hf))))

end RegularCapacity.Rigidity
end
