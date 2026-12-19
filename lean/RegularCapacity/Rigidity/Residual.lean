import RegularCapacity.Rigidity.Marginal

/-!
# A bounded innovation orthogonal to every observation test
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

def error (X G Y : Ω → ℝ) (F : Signal) (ω : Ω) := (Y ω - F.f (pair X G ω))/2

omit [IsProbabilityMeasure μ] in
theorem conditional_signal (h : Joint μ X G Y M N) (F : Signal) :
    Bounded μ (F.f ∘ pair X G) :=
  ⟨F.measurable.comp h.input.measurable,Eventually.of_forall fun _ => F.bound _⟩

omit [IsProbabilityMeasure μ] in
theorem residual (h : Joint μ X G Y M N) (F : Signal) :
    Bounded μ (error X G Y F) := by
  have hf := conditional_signal h F
  refine ⟨(h.last.measurable.sub hf.measurable).div_const 2,?_⟩
  filter_upwards [h.last.bound,hf.bound] with ω hy hb
  rw [error,norm_div,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact (div_le_one (by norm_num : (0:ℝ) < 2)).2
    ((norm_sub_le _ _).trans ((add_le_add hy hb).trans (by norm_num)))

theorem annihilate (h : Joint μ X G Y M N) (hf : Predicts μ X G Y F) {p : ℝ × ℝ → ℝ}
    (hm : Measurable p) (hb : ∀ z, ‖p z‖ ≤ 1) :
    (∫ ω, error X G Y F ω * p (pair X G ω) ∂μ) = 0 := by
  have hi : Integrable (p ∘ pair X G) μ :=
    integ (hm.comp h.input.measurable) (fun _ => hb _)
  have h₁ : Integrable (fun ω => p (pair X G ω)*Y ω) μ :=
    hi.mul_bdd h.last.measurable.aestronglyMeasurable h.last.bound
  have hg := conditional_signal h F
  have h₂ : Integrable (fun ω => p (pair X G ω)*F.f (pair X G ω)) μ :=
    hi.mul_bdd hg.measurable.aestronglyMeasurable hg.bound
  calc
    _ = ∫ ω, (p (pair X G ω)*Y ω-p (pair X G ω)*F.f (pair X G ω))/2 ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun _ => by unfold error; ring
    _ = 0 := by
      rw [integral_div,integral_sub h₁ h₂,predict h.input.measurable h.last hf hm hi,sub_self,
        zero_div]

end RegularCapacity.Rigidity
end
