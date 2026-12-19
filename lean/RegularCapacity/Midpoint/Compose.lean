import RegularCapacity.Midpoint.Link

/-!
# Two successive transitions driven by independent Gaussian variables
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Midpoint

open MeasureTheory Filter Topology Set
open Columns Flow Connector Retiming
open Smoothing (normal)
open scoped Real
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X Y : Ω → ℝ} {M N K : Law} {F H : Signal}
variable {x y z : ℝ} {P : Columns.Path}
abbrev Sample := (ℝ × ℝ) × ℝ

def law (M : Law) := (base M).prod normal

instance prob (M : Law) : IsProbabilityMeasure (law M) := by unfold law; infer_instance

abbrev start (p : Sample) := p.1.1
abbrev first (p : Sample) := p.1.2
abbrev second (p : Sample) := p.2

def mid (F : Signal) (p : Sample) := F.f p.1
def last (F H : Signal) := next H F.f
def noise (a b : ℝ) (p : Sample) := a * first p + b * second p

theorem initial_law (M : Law) : MeasurePreserving start (law M) M.μ :=
  (Static.initial M).comp (measurePreserving_fst (μ := base M) (ν := normal))

theorem middle_law (hf : Link M N F) : MeasurePreserving (mid F) (law M) N.μ :=
  hf.output.comp (measurePreserving_fst (μ := base M) (ν := normal))

theorem last_law (hf : Link M N F) (hh : Link N K H) :
    MeasurePreserving (last F H) (law M) K.μ := hh.law hf.output

theorem input_law (M : Law) {a b : ℝ} (he : a^2 + b^2 = 1) :
    MeasurePreserving (pair start (noise a b)) (law M) (base M) := by
  have ha := measurePreserving_prodAssoc M.μ normal normal
  have hr := (MeasurePreserving.id M.μ).prod (orthogonal he)
  exact (measurePreserving_fst (μ := base M) (ν := normal)).comp (ha.symm.comp (hr.comp ha))

theorem test (hf : Link M N F) (hh : Link N K H) {p : ℝ → ℝ} (hi : Integrable p M.μ) :
    (∫ z, p (start z)*last F H z ∂law M) = ∫ z, p (start z)*start z ∂law M := by
  have hj : Integrable (p ∘ Prod.fst) (base M) :=
    ((Static.initial M).integrable_comp hi.aestronglyMeasurable).2 hi
  calc
    _ = ∫ z, p z.1 * F.f z ∂base M := hh.test hf.output hj
    _ = ∫ x, p x * x ∂M.μ := hf.test (MeasurePreserving.id M.μ) hi
    _ = _ := (Polarization.pull (initial_law M)
      (hi.aestronglyMeasurable.mul measurable_id.aestronglyMeasurable)).symm

theorem joint (hf : Link M N F) (hh : Link N K H) {a b : ℝ} (he : a^2 + b^2 = 1) :
    Joint (law M) start (noise a b) (last F H) M K := by
  have hx := bounded_law (initial_law M)
  have hy := bounded_law (last_law hf hh)
  refine ⟨input_law M he,last_law hf hh,?_⟩
  have hg : Measurable[info start] start := measurable_iff_comap_le.mpr le_rfl
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hx.measurable.comap_le hy.int
    (fun _ _ _ => hx.int.integrableOn) ?_ hg.stronglyMeasurable.aestronglyMeasurable
  rintro _ ⟨S,hs,rfl⟩ _
  let p := S.indicator (fun _ => (1:ℝ))
  have hi : Integrable p M.μ := (integrable_const 1).indicator hs
  have eh (f : Sample → ℝ) :
      (∫ z, p (start z)*f z ∂law M) = ∫ z in start ⁻¹' S, f z ∂law M := by
    rw [← integral_indicator (hx.measurable hs)]
    apply integral_congr_ae
    refine Eventually.of_forall fun z => ?_
    by_cases hz : start z ∈ S <;> simp [p,hz]
  rw [← eh,← eh, test hf hh hi]

end RegularCapacity.Midpoint
end
