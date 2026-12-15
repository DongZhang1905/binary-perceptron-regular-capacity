import Mathlib.Probability.ConditionalExpectation
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Conditioning a payoff of two independent observations
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Bridge

open MeasureTheory Filter Topology Set
open ProbabilityTheory
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}
variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
variable {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}

def marginal (ν : Measure β) (f : α × β → ℝ) (x : α) := ∫ y, f (x,y) ∂ν

theorem meas_marginal (ν : Measure β) [SFinite ν] {f : α × β → ℝ}
    (hf : Measurable f) : Measurable (marginal ν f) :=
  (StronglyMeasurable.integral_prod_right (f := fun x y => f (x,y))
    (ν := ν) hf.stronglyMeasurable).measurable

theorem factor {T : Ω → ℝ} (h : AEStronglyMeasurable[MeasurableSpace.comap X inferInstance] T μ) :
    ∃ f : α → ℝ, Measurable f ∧ T =ᵐ[μ] (fun ω => f (X ω)) := by
  obtain ⟨g,hg,he⟩ := h
  obtain ⟨f,hf,rfl⟩ := hg.exists_eq_measurable_comp
  exact ⟨f,hf.measurable,he⟩

variable [IsProbabilityMeasure μ]

theorem product_conditional (hx : Measurable X) (hy : Measurable Y)
    (hi : IndepFun X Y μ) {f : α × β → ℝ} (hf : Measurable f)
    (h : Integrable (fun ω => f (X ω,Y ω)) μ) :
    μ[fun ω => f (X ω,Y ω) | MeasurableSpace.comap X inferInstance] =ᵐ[μ]
      fun ω => marginal (μ.map Y) f (X ω) := by
  have he := hi.map_prod_eq_prod_map_map hx.aemeasurable hy.aemeasurable
  have hm := meas_marginal (μ.map Y) hf
  have hc : Integrable f ((μ.map X).prod (μ.map Y)) := by
    rw [← he]
    exact (integrable_map_measure hf.aestronglyMeasurable
      (hx.prodMk hy).aemeasurable).2 h
  have hn : Integrable (fun ω => marginal (μ.map Y) f (X ω)) μ :=
    hc.integral_prod_left.comp_measurable hx
  have h₀ : Measurable[MeasurableSpace.comap X inferInstance] X := Measurable.of_comap_le le_rfl
  refine (ae_eq_condExp_of_forall_setIntegral_eq hx.comap_le h
    (fun _ _ _ => hn.integrableOn) ?_ (hm.comp h₀).aestronglyMeasurable).symm
  rintro _ ⟨s,hs,rfl⟩ _
  have eq := setIntegral_map (μ := μ) (hs.prod (MeasurableSet.univ (α := β))) hf.aestronglyMeasurable
    (hx.prodMk hy).aemeasurable
  rw [he,setIntegral_prod _ hc.integrableOn] at eq
  have eq' := setIntegral_map (μ := μ) hs hm.aestronglyMeasurable hx.aemeasurable
  rw [← eq']
  simpa only [marginal,Measure.restrict_univ,prod_univ,preimage_preimage,Function.comp_def]
    using eq

end RegularCapacity.Bridge
end
