import RegularCapacity.Rigidity.Residual

/-!
# Preserving the full product law of the two Gaussian inputs and the initial state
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

def triple (X G : Ω → ℝ) (z : Ω × ℝ) := (pair X G z.1,z.2)

theorem independence (h : Joint μ X G Y M N) (hf : Predicts μ X G Y F) :
    MeasurePreserving (triple X G) (bias μ (error X G Y F)) ((base M).prod normal) := by
  let W := error X G Y F
  have hw := residual h F
  have := probability hw
  have ht : MeasurePreserving (triple X G) (μ.prod normal) ((base M).prod normal) :=
    h.input.prod (MeasurePreserving.id normal)
  refine identify ht.measurable (fun p hm hb => ?_)
  have hi : Integrable (p ∘ triple X G) (μ.prod normal) :=
    integ (hm.comp ht.measurable) (fun _ => hb _)
  have hj := hi.bdd_mul (bounded hw).measurable.aestronglyMeasurable (bounded hw).bound
  have he : (∫ z, perturb W z * p (triple X G z) ∂μ.prod normal) = 0 := by
    simp only [Function.comp_apply] at hj
    rw [integral_prod_symm _ hj]
    apply integral_eq_zero_of_ae
    refine Eventually.of_forall fun j => ?_
    have hp : Measurable (fun q => p (q,j)) :=
      hm.comp (measurable_id.prodMk measurable_const)
    have hz := annihilate h hf hp (fun q => hb (q,j))
    calc
      _ = ∫ ω, (error X G Y F ω*p (pair X G ω,j))*cap j ∂μ := by
        apply integral_congr_ae
        exact Eventually.of_forall fun ω => by simp only [perturb,triple]; ring
      _ = 0 := by rw [integral_mul_const,hz,zero_mul]
  simp only [Function.comp_def] at hi
  rw [change hw hi,he,add_zero]
  exact Polarization.pull ht hm.aestronglyMeasurable

end RegularCapacity.Rigidity
end
