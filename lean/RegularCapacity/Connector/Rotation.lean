import RegularCapacity.Connector.Marginal

/-!
# The observed and hidden Gaussian coordinates after adjoining independent noise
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
variable {s t C : ℝ} {q : ℝ × ℝ → ℝ}

def axis (X G : Ω → ℝ) (s : ℝ) (z : Ω × ℝ) := (X z.1,√s*G z.1+√(1-s)*z.2)
def extra (G : Ω → ℝ) (s : ℝ) (z : Ω × ℝ) := √(1-s)*G z.1-√s*z.2

theorem Joint.axes_law (h : Joint μ X G Y M N) (hs : s ∈ Icc (0:ℝ) 1) :
    MeasurePreserving (fun z => (axis X G s z,extra G s z)) (μ.prod normal)
      ((base M).prod normal) := by
  have hm := h.input.prod (MeasurePreserving.id normal)
  have ha := measurePreserving_prodAssoc M.μ normal normal
  have hr := (MeasurePreserving.id M.μ).prod (orthogonal (axes hs))
  exact ha.symm.comp (hr.comp (ha.comp hm))

theorem Joint.axis_law (h : Joint μ X G Y M N) (hs : s ∈ Icc (0:ℝ) 1) :
    MeasurePreserving (axis X G s) (μ.prod normal) (base M) :=
  measurePreserving_fst.comp (h.axes_law hs)

omit m in
theorem invert (X G : Ω → ℝ) (hs : s ∈ Icc (0:ℝ) 1) (z : Ω × ℝ) :
    √s*(axis X G s z).2+√(1-s)*extra G s z = G z.1 :=
  congrArg Prod.fst (undo (axes hs) (G z.1,z.2))

theorem Joint.replace (h : Joint μ X G Y M N) (hf : Predicts μ X G Y F)
    (hs : s ∈ Icc (0:ℝ) 1) (hm : Measurable q) (hb : ∀ z, ‖q z‖ ≤ C) :
    (∫ z, q (axis X G s z)*Y z.1 ∂μ.prod normal) =
      ∫ z, q (axis X G s z)*F.f (pair X G z.1) ∂μ.prod normal := by
  have hq : Measurable (fun z => q (axis X G s z)) := hm.comp (h.axis_law hs).measurable
  have hi := (h.last.int.comp_fst normal).bdd_mul hq.aestronglyMeasurable
    (Eventually.of_forall fun z => hb (axis X G s z))
  have hj := ((integ (μ := μ) (F.measurable.comp h.input.measurable)
    (fun ω => F.bound (pair X G ω))).comp_fst normal).bdd_mul hq.aestronglyMeasurable
    (Eventually.of_forall fun z => hb (axis X G s z))
  simp only [Function.comp_apply] at hj
  rw [integral_prod_symm _ hi,integral_prod_symm _ hj]
  apply integral_congr_ae
  refine Eventually.of_forall fun j => ?_
  let p := fun z : ℝ × ℝ => q (z.1,√s*z.2+√(1-s)*j)
  have hp : Measurable p := hm.comp (show Measurable
    (fun z : ℝ × ℝ => (z.1,√s*z.2+√(1-s)*j)) by fun_prop)
  exact predict h.input.measurable h.last hf hp (integ (hp.comp h.input.measurable) (fun _ => hb _))

end RegularCapacity.Connector
end
