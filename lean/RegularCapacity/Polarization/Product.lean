import RegularCapacity.Polarization.Adjust

/-!
# Two independent observations with a shared future
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Polarization

open MeasureTheory Filter Topology Set
variable {S : Type*} [MeasurableSpace S]
variable {ρ : Measure S} {ν : Measure ℝ} [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]
variable {f g : S × ℝ → ℝ}

abbrev triples (S : Type*) := (S × ℝ) × ℝ

def rev (w : triples S) : triples S := ((w.1.1,w.2),w.1.2)

def lift (f : S × ℝ → ℝ) (w : triples S) := f w.1

def change (f : S × ℝ → ℝ) (w : triples S) :=
  adjust w.1.2 w.2 (lift f w) (lift f (rev w))

omit [MeasurableSpace S] in
theorem reversed (w : triples S) : rev (rev w) = w := rfl

theorem preserves (ρ : Measure S) (ν : Measure ℝ)
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν] :
    MeasurePreserving rev ((ρ.prod ν).prod ν) ((ρ.prod ν).prod ν) := by
  have h := measurePreserving_prodAssoc ρ ν ν
  exact (MeasurePreserving.symm MeasurableEquiv.prodAssoc h).comp
    (((MeasurePreserving.id ρ).prod Measure.measurePreserving_swap).comp h)

theorem change_meas (hf : Measurable f) : Measurable (change f) := by
  unfold change adjust clip lift rev
  fun_prop

omit [IsProbabilityMeasure ρ] in
theorem lift_mem (hf : MemLp f 2 (ρ.prod ν)) : MemLp (lift f) 2 ((ρ.prod ν).prod ν) :=
  hf.comp_measurePreserving measurePreserving_fst

theorem change_mem (hf : Measurable f) (hi : MemLp f 2 (ρ.prod ν)) :
    MemLp (change f) 2 ((ρ.prod ν).prod ν) := by
  have h := lift_mem hi
  have hm := h.comp_measurePreserving (preserves ρ ν)
  apply (memLp_two_iff_integrable_sq (change_meas hf).aestronglyMeasurable).2
  refine (h.integrable_sq.add hm.integrable_sq).mono_nonneg
    ((change_meas hf).pow_const 2).aestronglyMeasurable (Eventually.of_forall fun _ => sq_nonneg _)
    (Eventually.of_forall ?_)
  intro w
  have hp : change f w ^ 2+change f (rev w)^2+
      (change f w-lift f w)^2 + (change f (rev w)-lift f (rev w))^2 ≤
      lift f w ^ 2 + lift f (rev w) ^ 2 := norm_drop _ _ _ _
  change change f w^2 ≤ lift f w^2 + lift f (rev w)^2
  linarith only [hp,sq_nonneg (change f (rev w)),sq_nonneg (change f w-lift f w),
    sq_nonneg (change f (rev w)-lift f (rev w))]

theorem pull {A T : Type*} [MeasurableSpace A] [MeasurableSpace T]
    {α : Measure A} {β : Measure T} {X : A → T} (h : MeasurePreserving X α β)
    {g : T → ℝ} (hg : AEStronglyMeasurable g β) :
    ∫ x, g (X x) ∂α = ∫ t, g t ∂β := by
  rw [← h.map_eq] at hg ⊢
  exact (integral_map h.measurable.aemeasurable hg).symm

theorem compare {u v : triples S → ℝ}
    (hu : Integrable u ((ρ.prod ν).prod ν)) (hv : Integrable v ((ρ.prod ν).prod ν))
    (h : ∀ w, u w + u (rev w) ≤ v w + v (rev w)) :
    ∫ w, u w ∂(ρ.prod ν).prod ν ≤ ∫ w, v w ∂(ρ.prod ν).prod ν := by
  have he := preserves ρ ν
  have hu' := (he.integrable_comp hu.aestronglyMeasurable).2 hu
  have hv' := (he.integrable_comp hv.aestronglyMeasurable).2 hv
  have hh := integral_mono (hu.add hu') (hv.add hv') h
  rw [integral_add' hu hu',integral_add' hv hv'] at hh
  simp only [Function.comp_def,pull he hu.aestronglyMeasurable,pull he hv.aestronglyMeasurable] at hh
  linarith

end RegularCapacity.Polarization
end
