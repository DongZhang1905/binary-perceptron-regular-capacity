import RegularCapacity.Projection.Substitution

/-!
# The total and each remaining column budget

Transport an integrable squared affinity from the whole unit interval.
Only the suffix from the initial variance to one is charged.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Projection

open MeasureTheory Filter Topology

open Set
namespace TimeChange

variable {μ : Measure ℝ} [NullSingletonClass μ] {t c : ℝ → ℝ} (C : TimeChange μ t)

theorem revealed (hc : IntegrableOn c (Ioc 0 1)) :
    Integrable c (Measure.map t C.weighted) := by
  rw [C.substitute]
  exact hc.mono_set (Ioc_subset_Ioc C.initial le_rfl)

theorem pullback (hc : IntegrableOn c (Ioc 0 1)) :
    Integrable (fun x => C.T x*c (t x)) μ := by
  have h := (C.revealed hc)
  have hi := (integrable_map_measure h.1 C.monotone.measurable.aemeasurable).mp h
  unfold weighted at hi
  rw [integrable_withDensity_iff C.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hi
  apply hi.congr
  exact Eventually.of_forall fun x => by
    dsimp only
    rw [Function.comp_apply,ENNReal.toReal_ofReal (C.nonneg _),mul_comm]

theorem total_eq (hc : IntegrableOn c (Ioc 0 1)) :
    (∫ x, C.T x*c (t x) ∂μ) = ∫ s in Ioc C.start 1, c s := by
  rw [← C.substitute,integral_map C.monotone.measurable.aemeasurable (C.revealed hc).1,
    weighted,integral_withDensity_eq_integral_toReal_smul C.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    dsimp only
    rw [ENNReal.toReal_ofReal (C.nonneg _),smul_eq_mul]

theorem tail_eq (hc : IntegrableOn c (Ioc 0 1)) (r : ℝ) :
    (∫ x in {x | r < t x}, C.T x*c (t x) ∂μ) =
      ∫ s in Ioc (max C.start r) 1, c s := by
  have h := C.total_eq (Integrable.indicator hc (measurableSet_Ioi (a := r)))
  rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
    inter_comm,Ioc_inter_Ioi] at h
  rw [show {x | r < t x} = t ⁻¹' Ioi r from rfl,← h,← integral_indicator (C.monotone.measurable (measurableSet_Ioi (a := r)))]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  by_cases hx : r < t x <;> simp [hx]

theorem bound (hc : IntegrableOn c (Ioc 0 1)) (hpos : ∀ s, 0 ≤ c s) :
    (∫ x, C.T x*c (t x) ∂μ) ≤ (∫ s in Ioc 0 1, c s) ∧
    ∀ r ∈ Icc (0:ℝ) 1,
      (∫ x in {x | r < t x}, C.T x*c (t x) ∂μ) ≤ ∫ s in Ioc r 1, c s := by
  constructor
  · rw [C.total_eq hc]
    exact setIntegral_mono_set hc (Eventually.of_forall hpos)
      (Eventually.of_forall (Ioc_subset_Ioc C.initial le_rfl))
  · intro r hr
    rw [C.tail_eq hc]
    exact setIntegral_mono_set (hc.mono_set (Ioc_subset_Ioc hr.1 le_rfl))
      (Eventually.of_forall hpos)
      (Eventually.of_forall (Ioc_subset_Ioc (le_max_right _ _) le_rfl))

end TimeChange
end RegularCapacity.Projection
end
