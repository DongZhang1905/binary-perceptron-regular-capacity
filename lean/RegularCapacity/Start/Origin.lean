import RegularCapacity.Midpoint.Switch

/-!
# The observation at zero variance and the centered output law
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Start

open MeasureTheory Filter Topology Set
open Columns Flow Connector Retiming
open Smoothing (normal)
open scoped Real
variable {M N K : Law} {P : Columns.Path} {F H : Signal}
variable {x y z r t a b : ℝ} {f g : ℝ → ℝ}

theorem dirac (hz : M.moment = 0) : M.μ = Measure.dirac 0 := by
  have he : (id : ℝ → ℝ) =ᵐ[M.μ] (fun _ => (0:ℝ)) := M.zero_iff.mp hz
  simpa only [Measure.map_id,Measure.map_const,measure_univ,one_smul] using Measure.map_congr he

def insert (g : ℝ) : ℝ × ℝ := (0,g)

theorem embed (hz : M.moment = 0) : MeasurePreserving insert normal (base M) := by
  refine Rigidity.identify (measurable_const.prodMk measurable_id) ?_
  intro p hm hb
  have hp : Integrable p (M.μ.prod normal) := integ hm hb
  rw [base,integral_prod _ hp,dirac hz,integral_dirac]
  rfl

theorem zero_row (hz : M.moment = 0) (hf : Midpoint.Link M N F) :
    (∫ g, F.row 0 g ∂normal) = 0 := by
  have h := hf.mean
  rw [dirac hz,ae_dirac_eq,Filter.eventually_pure] at h
  exact h

theorem output (hz : M.moment = 0) (hf : Midpoint.Link M N F) :
    MeasurePreserving (F.row 0) normal N.μ := hf.output.comp (embed hz)

theorem centered (hz : M.moment = 0) (hf : Midpoint.Link M N F) :
    (∫ y, y ∂N.μ) = 0 :=
  (Polarization.pull (output hz hf) measurable_id.aestronglyMeasurable).symm.trans
    (zero_row hz hf)

theorem evaluate (hz : M.moment = 0) (F : Signal) :
    Cov normal id (F.row 0) = score M F :=
  Polarization.pull (embed hz) (score_int M F).aestronglyMeasurable

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {G Y : Ω → ℝ}

theorem joint (hz : M.moment = 0) (hc : (∫ y, y ∂N.μ) = 0)
    (hg : MeasurePreserving G μ normal) (hy : MeasurePreserving Y μ N.μ) :
    Joint μ (fun _ => 0) G Y M N := by
  refine ⟨(embed hz).comp hg,hy,?_⟩
  have hm : Measurable (fun _ : Ω => (0:ℝ)) := measurable_const
  have hi := (bounded_law hy).int
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm.comap_le hi
    (fun _ _ _ => (integrable_const _).integrableOn) ?_
    (stronglyMeasurable_const.aestronglyMeasurable)
  rintro _ ⟨S,_,rfl⟩ _
  by_cases hs : (0:ℝ) ∈ S
  · have he : (∫ ω, Y ω ∂μ) = 0 :=
      (Polarization.pull hy measurable_id.aestronglyMeasurable).trans hc
    simp [preimage_const_of_mem hs,he]
  simp [preimage_const_of_notMem hs]

end RegularCapacity.Start
end
