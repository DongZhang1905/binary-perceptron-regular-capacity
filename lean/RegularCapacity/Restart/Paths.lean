import RegularCapacity.Continuation.Witness
import RegularCapacity.Canonical.Observations

/-!
# The starting value and the Brownian path as common observations
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Restart

open MeasureTheory Filter Topology Set
open ProbabilityTheory Canonical
open ProbabilityTheory.BrownianReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {W : NNReal → Ω → ℝ} {Y : Ω → ℝ} {τ : Measure ℝ} {s t : NNReal}

abbrev Sample := ℝ × Paths

def read (Y : Ω → ℝ) (W : NNReal → Ω → ℝ) (ω : Ω) : Sample := (Y ω,fun t => W t ω)

def stop (s : NNReal) (z : Sample) : Sample := (z.1,fun t => z.2 (min t s))

theorem stop_meas (s : NNReal) : Measurable (stop s) :=
  measurable_fst.prodMk (Measurable.of_eval fun t =>
    (measurable_pi_apply (min t s)).comp measurable_snd)

omit [IsProbabilityMeasure μ] in
theorem law_path (hw : IsPreBrownianReal W μ) (hm : ∀ t, Measurable (W t)) :
    MeasurePreserving (fun ω t => W t ω) μ Canonical.law := by
  have he := Measurable.of_eval (f := fun ω t => W t ω) hm
  refine ⟨he,IsProjectiveLimit.unique (α := fun _ : NNReal => ℝ) (P := projectiveFamily) ?_
    (isProjectiveLimit_projectiveLimit isProjectiveMeasureFamily_projectiveFamily)⟩
  intro I
  rw [Measure.map_map (Finset.measurable_restrict I) he]
  exact (hw.hasLaw I).map_eq

theorem joint_law (hy : MeasurePreserving Y μ τ) (hw : IsPreBrownianReal W μ)
    (hm : ∀ t, Measurable (W t)) (hi : IndepFun Y (fun ω t => W t ω) μ) :
    MeasurePreserving (read Y W) μ (τ.prod Canonical.law) := by
  have hp := law_path hw hm
  refine ⟨hy.measurable.prodMk hp.measurable,?_⟩
  exact (hi.map_prod_eq_prod_map_map hy.measurable.aemeasurable
    hp.measurable.aemeasurable).trans (by rw [hy.map_eq,hp.map_eq])

omit m in
theorem available {m' : MeasurableSpace Ω} (hy : Measurable[m'] Y)
    (hw : ∀ t ≤ s, Measurable[m'] (W t)) :
    Measurable[m'] (stop s ∘ read Y W) :=
  hy.prodMk (Measurable.of_eval fun t => hw _ (min_le_right t s))

theorem past_le (hw : ∀ t, Measurable (W t)) (s : NNReal) :
    MeasurableSpace.comap Y inferInstance ⊔ MathFin.ItoIntegralL2.natFiltration hw s ≤
      MeasurableSpace.comap (stop s ∘ read Y W) inferInstance := by
  have hm : Measurable[MeasurableSpace.comap (stop s ∘ read Y W) inferInstance]
      (stop s ∘ read Y W) := Measurable.of_comap_le le_rfl
  refine sup_le (measurable_fst.comp hm).comap_le ?_
  apply iSup_le
  intro t
  apply iSup_le
  intro ht
  have he := (measurable_pi_apply t).comp (measurable_snd.comp hm)
  simp only [Function.comp_def,stop,read,min_eq_left ht] at he
  exact he.comap_le

end RegularCapacity.Restart
end
