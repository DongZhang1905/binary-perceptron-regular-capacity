import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.IdentDistrib

/-!
# Independent copies preserve each marginal law and independence of pairs
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Motion

open MeasureTheory Filter Topology Set
open ProbabilityTheory
variable {Ω D H I : Type*} [MeasurableSpace Ω] [MeasurableSpace D] [MeasurableSpace H]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype I]

def copies (I : Type*) [Fintype I] (μ : Measure Ω) := Measure.pi (fun _ : I => μ)

instance copies_probability (I : Type*) [Fintype I] :
    IsProbabilityMeasure (copies I μ) := by unfold copies; infer_instance

def collect (I : Type*) (f : Ω → D) (z : I → Ω) (i : I) := f (z i)

omit [Fintype I] in
theorem measurable_collect (I : Type*) {f : Ω → D} (hf : Measurable f) :
    Measurable (collect I f) :=
  Measurable.of_eval fun i => hf.comp (measurable_pi_apply i)

theorem map_collect (I : Type*) [Fintype I] {f : Ω → D} (hf : Measurable f) :
    (copies I μ).map (collect I f) = copies I (μ.map f) :=
  (measurePreserving_pi (fun _ : I => μ) (fun _ => μ.map f)
    (f := fun _ => f) (fun _ => ⟨hf,rfl⟩)).map_eq

theorem collect_ident (I : Type*) [Fintype I] {f g : Ω → D} (hf : Measurable f)
    (hg : Measurable g) (h : IdentDistrib f g μ μ) :
    IdentDistrib (collect I f) (collect I g) (copies I μ) (copies I μ) := by
  refine ⟨(measurable_collect I hf).aemeasurable,(measurable_collect I hg).aemeasurable,?_⟩
  rw [map_collect I hf,map_collect I hg,h.map_eq]

theorem collect_indep (I : Type*) [Fintype I] {f : Ω → D} {g : Ω → H} (hf : Measurable f)
    (hg : Measurable g) (h : IndepFun f g μ) :
    IndepFun (collect I f) (collect I g) (copies I μ) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_collect I hf).aemeasurable
    (measurable_collect I hg).aemeasurable,map_collect I hf,map_collect I hg]
  let e := MeasurableEquiv.arrowProdEquivProdArrow D H I
  change (copies I μ).map (e ∘ collect I (fun z => (f z,g z))) = _
  rw [← Measure.map_map e.measurable (measurable_collect I (hf.prodMk hg)),
    map_collect I (hf.prodMk hg),h.map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable]
  exact (measurePreserving_arrowProdEquivProdArrow D H I (fun _ => μ.map f)
    (fun _ => μ.map g)).map_eq

end RegularCapacity.Motion
end
