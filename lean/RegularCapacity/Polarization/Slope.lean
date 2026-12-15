import RegularCapacity.Polarization.Mean

/-!
# Nonnegativity under averaging and the slope of the conditional mean
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Polarization

open MeasureTheory Filter Topology Set
open Bridge
variable {S : Type*} [MeasurableSpace S]
variable {ρ : Measure S} {ν : Measure ℝ} [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]
variable {f g : S × ℝ → ℝ}

theorem positive {z : S → ℝ} (hf : Measurable f) (hi : MemLp f 2 (ρ.prod ν))
    (h : ∀ᵐ w ∂ρ.prod ν, 0 ≤ w.2+z w.1+f w) :
    ∀ᵐ w ∂ρ.prod ν, 0 ≤ w.2+z w.1+improve ν f w := by
  have hh := measurePreserving_fst (μ := ρ.prod ν) (ν := ν)
  have h₁ := hh.quasiMeasurePreserving.ae h
  have h₂ := (hh.comp (preserves ρ ν)).quasiMeasurePreserving.ae h
  have ha : ∀ᵐ w ∂(ρ.prod ν).prod ν, -(w.1.2+z w.1.1) ≤ change f w := by
    filter_upwards [h₁,h₂] with w hw hw'
    exact neg_le_iff_add_nonneg'.mpr (feasible hw hw')
  have hc := change_mem hf hi
  filter_upwards [Measure.ae_ae_of_ae_prod ha,
    (hc.integrable (by norm_num : (1:ENNReal) ≤ 2)).prod_right_ae] with w hw hh'
  have hu := integral_mono_ae (integrable_const (-(w.2+z w.1))) hh' hw
  rw [integral_const,probReal_univ,one_smul] at hu
  exact neg_le_iff_add_nonneg'.mp hu

def expected (ρ : Measure S) (f : S × ℝ → ℝ) (x : ℝ) := ∫ s, f (s,x) ∂ρ

theorem expected_meas (ρ : Measure S) [IsProbabilityMeasure ρ] (hf : Measurable f) :
    Measurable (expected ρ f) :=
  meas_marginal ρ (hf.comp measurable_swap)

theorem slope_mean (hi : MemLp f 2 (ρ.prod ν))
    (hh : ∀ᵐ w ∂(ρ.prod ν).prod ν, slope w.1.2 w.2 (lift f w) (lift f (rev w))) :
    ∀ᵐ p ∂ν.prod ν, slope p.1 p.2 (expected ρ f p.1) (expected ρ f p.2) := by
  have hm := MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc ρ ν ν)
  have ha := (hm.comp Measure.measurePreserving_swap).quasiMeasurePreserving.ae hh
  have hf := (hi.integrable (by norm_num : (1:ENNReal) ≤ 2)).prod_left_ae
  filter_upwards [Measure.ae_ae_of_ae_prod ha,
    (measurePreserving_fst (μ := ν) (ν := ν)).quasiMeasurePreserving.ae hf,
    (measurePreserving_snd (μ := ν) (ν := ν)).quasiMeasurePreserving.ae hf] with p h₁ h₂ h₃
  have h : ∀ᵐ s ∂ρ, slope p.1 p.2 (f (s,p.1)) (f (s,p.2)) := h₁
  have hl := integral_mono_ae (integrable_const (min 0 (p.2-p.1))) (h₂.sub h₃)
    (h.mono fun _ h => h.1)
  have hu := integral_mono_ae (h₂.sub h₃) (integrable_const (max 0 (p.2-p.1)))
    (h.mono fun _ h => h.2)
  rw [integral_const,probReal_univ,one_smul,integral_sub' h₂ h₃] at hl hu
  exact ⟨hl,hu⟩

end RegularCapacity.Polarization
end
