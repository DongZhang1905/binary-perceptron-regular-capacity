import RegularCapacity.Projection.Triangle

/-!
# Stopping at flat portions of the clock

If a nonnegative integrable density has zero cumulative mass on a
measurable region, its restriction to that region vanishes almost
everywhere. There is no inverse-clock or strict monotonicity hypothesis.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Projection

open MeasureTheory Filter Topology

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {f : ℝ → ℝ}

theorem cumulative_zero (hf : Integrable f μ) (hp : ∀ x, 0 ≤ f x)
    (hz : ∀ x, f x*through μ f x = 0) :
    ∀ᵐ x ∂μ, f x = 0 := by
  obtain ⟨_,_,he⟩ := triangle hf hf
  have h (x) : f x*before μ f x ≤ f x*through μ f x := by
    apply mul_le_mul_of_nonneg_left _ (hp x)
    exact integral_mono_measure (Measure.restrict_mono Set.Iio_subset_Iic_self le_rfl)
      (Eventually.of_forall hp) hf.integrableOn
  have hl := integral_nonpos (μ := μ) (fun x => (h x).trans_eq (hz x))
  simp only [hz,integral_zero,zero_add] at he
  have hh : (∫ x, f x ∂μ) = 0 := by nlinarith
  exact (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hp) hf).mp hh

theorem through_zero_on (hf : Integrable f μ) (hp : ∀ x, 0 ≤ f x)
    {S : Set ℝ} (hs : MeasurableSet S) (hz : ∀ x ∈ S, through μ f x ≤ 0) :
    ∀ᵐ x ∂μ, x ∈ S → f x = 0 := by
  have h₀ : ∀ x, 0 ≤ S.indicator f x := fun x => Set.indicator_nonneg (fun y _ => hp y) x
  have h₁ : ∀ x, S.indicator f x*through μ (S.indicator f) x = 0 := by
    intro x
    by_cases hx : x ∈ S
    · have ht : through μ (S.indicator f) x ≤ through μ f x :=
        integral_mono (hf.indicator hs).integrableOn hf.integrableOn
          (Set.indicator_le_self' (fun y _ => hp y))
      have he : through μ (S.indicator f) x = 0 :=
        (ht.trans (hz x hx)).antisymm (integral_nonneg h₀)
      rw [he,mul_zero]
    · rw [Set.indicator_of_notMem hx,zero_mul]
  filter_upwards [cumulative_zero (hf.indicator hs) h₀ h₁] with x hx
  intro h
  rwa [Set.indicator_of_mem h] at hx

end RegularCapacity.Projection
end
