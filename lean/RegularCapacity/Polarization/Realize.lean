import RegularCapacity.Polarization.Slope

/-!
# Transferring the estimates to a given probability space
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Polarization

open MeasureTheory Filter Topology Set
open ProbabilityTheory Projection Bridge
variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
variable {μ : Measure Ω} {ρ : Measure S} {ν : Measure ℝ}
variable [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]
variable {p : Ω → S × ℝ} {f g : S × ℝ → ℝ}
variable {D E W V : Lp ℝ 2 μ}

structure Realizes (p : Ω → S × ℝ) (f : S × ℝ → ℝ) (D : Lp ℝ 2 μ) : Prop where
  meas : Measurable f
  eq : ⇑D =ᵐ[μ] f ∘ p

variable (hp : MeasurePreserving p μ (ρ.prod ν))

include hp

omit [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν] in
theorem mem (hf : Realizes p f D) : MemLp f 2 (ρ.prod ν) := by
  rw [← hp.map_eq]
  exact (memLp_map_measure_iff hf.meas.aestronglyMeasurable hp.measurable.aemeasurable).2
    (MemLp.ae_eq hf.eq (Lp.memLp D))

omit [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν] in
theorem energy (hf : Realizes p f D) : ‖D‖^2 = ∫ u, f u ^ 2 ∂ρ.prod ν := by
  rw [norm_sq,← pull hp (mem hp hf).integrable_sq.aestronglyMeasurable]
  exact integral_congr_ae (hf.eq.mono fun _ he => congrArg (· ^ 2) he)

omit hp in
theorem sub (hf : Realizes p f D) (hg : Realizes p g E) : Realizes p (f-g) (D-E) := by
  refine ⟨hf.meas.sub hg.meas,?_⟩
  filter_upwards [hf.eq,hg.eq,Lp.coeFn_sub D E] with ω h₁ h₂ h₃
  rw [h₃,Pi.sub_apply,h₁,h₂]
  rfl

theorem exists_improved (hf : Realizes p f D) :
    ∃ W : Lp ℝ 2 μ, Realizes p (improve ν f) W := by
  have hm := (improve_mem hf.meas (mem hp hf)).comp_measurePreserving hp
  exact ⟨hm.toLp _,improve_meas ν hf.meas,hm.coeFn_toLp⟩

theorem closer (hf : Realizes p f D) (hg : Realizes p g E)
    (hw : Realizes p (improve ν f) W) (hv : Realizes p (improve ν g) V) :
    ‖W-V‖ ≤ ‖D-E‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [energy hp (sub hw hv),energy hp (sub hf hg)]
  exact distance hf.meas (mem hp hf) hg.meas (mem hp hg)

theorem smaller (hf : Realizes p f D) (hw : Realizes p (improve ν f) W) : ‖W‖ ≤ ‖D‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [energy hp hw,energy hp hf]
  exact le_trans (le_add_of_nonneg_right (integral_nonneg (fun _ => sq_nonneg _)))
    (drop hf.meas (mem hp hf))

theorem preserves_terminal (hf : Realizes p f D) (hw : Realizes p (improve ν f) W)
    {z : S → ℝ} {Z : Lp ℝ 2 μ} (hz : Measurable z)
    (he : ⇑Z =ᵐ[μ] fun ω => (p ω).2 + z (p ω).1)
    (hd : ∀ᵐ ω ∂μ, 0 ≤ Z ω+D ω) : ∀ᵐ ω ∂μ, 0 ≤ Z ω+W ω := by
  have hs : ∀ᵐ u ∂ρ.prod ν, 0 ≤ u.2 + z u.1 + f u := by
    apply (hp.hasLaw.ae_iff (p := fun u => 0 ≤ u.2 + z u.1 + f u)
      (measurableSet_setOfPred.mp (measurableSet_le measurable_const
        ((measurable_snd.add (hz.comp measurable_fst)).add hf.meas)))).mp
    filter_upwards [hd,he,hf.eq] with ω h h' h''
    rwa [h',h''] at h
  filter_upwards [hp.quasiMeasurePreserving.ae (positive hf.meas (mem hp hf) hs),he,hw.eq]
    with ω h h' h''
  rw [h',h'']
  exact h

theorem ordered (hf : Realizes p f D) (hw : Realizes p (improve ν f) D) :
    ∀ᵐ u ∂ν.prod ν, slope u.1 u.2 (expected ρ f u.1) (expected ρ f u.2) := by
  apply slope_mean (mem hp hf)
  apply equal_case hf.meas (mem hp hf)
  rw [← energy hp hf,← energy hp hw]

end RegularCapacity.Polarization
end
