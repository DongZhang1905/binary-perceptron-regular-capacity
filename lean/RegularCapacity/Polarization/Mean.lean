import RegularCapacity.Polarization.Average

/-!
# A nonexpansive averaging operator with a strict drop unless slopes are ordered
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Polarization

open MeasureTheory Filter Topology Set
open Bridge
variable {S : Type*} [MeasurableSpace S]
variable {ρ : Measure S} {ν : Measure ℝ} [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]
variable {f g : S × ℝ → ℝ}

def improve (ν : Measure ℝ) (f : S × ℝ → ℝ) := marginal ν (change f)

theorem improve_meas (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hf : Measurable f) : Measurable (improve ν f) :=
  meas_marginal ν (change_meas hf)

theorem improve_mem (hf : Measurable f) (hi : MemLp f 2 (ρ.prod ν)) :
    MemLp (improve ν f) 2 (ρ.prod ν) := mean_mem (change_mem hf hi)

omit [IsProbabilityMeasure ρ] in
theorem lift_energy (hi : MemLp f 2 (ρ.prod ν)) :
    ∫ w, lift f w ^ 2 ∂(ρ.prod ν).prod ν = ∫ z, f z ^ 2 ∂ρ.prod ν :=
  pull measurePreserving_fst hi.integrable_sq.aestronglyMeasurable

theorem distance (hf : Measurable f) (hi : MemLp f 2 (ρ.prod ν))
    (hg : Measurable g) (hj : MemLp g 2 (ρ.prod ν)) :
    ∫ z, (improve ν f z-improve ν g z)^2 ∂ρ.prod ν ≤ ∫ z, (f z-g z)^2 ∂ρ.prod ν := by
  have hu := change_mem hf hi
  have hv := change_mem hg hj
  refine (mean_distance hu hv).trans (?_ : _ ≤ ∫ z, (f z-g z)^2 ∂ρ.prod ν)
  refine le_trans ?_ (le_of_eq (lift_energy (hi.sub hj)))
  exact compare (hu.sub hv).integrable_sq (lift_mem (hi.sub hj)).integrable_sq
    fun w => contract w.1.2 w.2 (lift f w) (lift f (rev w)) (lift g w) (lift g (rev w))

theorem drop (hf : Measurable f) (hi : MemLp f 2 (ρ.prod ν)) :
    (∫ z, improve ν f z ^ 2 ∂ρ.prod ν) +
      (∫ w, (change f w-lift f w)^2 ∂(ρ.prod ν).prod ν) ≤ ∫ z, f z ^ 2 ∂ρ.prod ν := by
  have hu := change_mem hf hi
  have hv := lift_mem hi
  refine le_trans (add_le_add (mean_bound hu) le_rfl) ?_
  erw [← integral_add hu.integrable_sq (hu.sub hv).integrable_sq,← lift_energy hi]
  apply compare (hu.integrable_sq.add (hu.sub hv).integrable_sq) hv.integrable_sq
  intro w
  change (change f w^2 + (change f w-lift f w)^2) +
    (change f (rev w)^2 + (change f (rev w)-lift f (rev w))^2) ≤ _
  rw [add_add_add_comm,← add_assoc]
  exact norm_drop w.1.2 w.2 (lift f w) (lift f (rev w))

theorem equal_case (hf : Measurable f) (hi : MemLp f 2 (ρ.prod ν))
    (he : (∫ z, f z^2 ∂ρ.prod ν) ≤ ∫ z, improve ν f z ^ 2 ∂ρ.prod ν) :
    ∀ᵐ w ∂(ρ.prod ν).prod ν, slope w.1.2 w.2 (lift f w) (lift f (rev w)) := by
  have hh := drop hf hi
  have hn : 0 ≤ᵐ[(ρ.prod ν).prod ν] fun w => (change f w-lift f w)^2 :=
    Eventually.of_forall fun _ => sq_nonneg _
  have hz : (∫ w, (change f w-lift f w)^2 ∂(ρ.prod ν).prod ν) = 0 :=
    le_antisymm (by linarith only [hh,he]) (integral_nonneg_of_ae hn)
  have ha := (integral_eq_zero_iff_of_nonneg_ae hn
    ((change_mem hf hi).sub (lift_mem hi)).integrable_sq).1 hz
  filter_upwards [ha,(preserves ρ ν).quasiMeasurePreserving.ae ha] with w hw hr
  have h₁ : change f w = lift f w := sub_eq_zero.mp (sq_eq_zero_iff.mp hw)
  have h₂ : change f (rev w) = lift f (rev w) := sub_eq_zero.mp (sq_eq_zero_iff.mp hr)
  rw [← h₁,← h₂]
  exact adjusted w.1.2 w.2 (lift f w) (lift f (rev w))

end RegularCapacity.Polarization
end
