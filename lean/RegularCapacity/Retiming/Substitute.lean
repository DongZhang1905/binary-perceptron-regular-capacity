import RegularCapacity.Retiming.Clock

/-!
# Exact substitution for the mixed variance clock on each subinterval
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Retiming

open MeasureTheory Filter Topology Set
open Columns Projection
variable {a b l r x y θ : ℝ} {v w : ℝ → ℝ} {P Q : Columns.Path}
variable {T : ℝ ≃o ℝ}

def weighted (v : ℝ → ℝ) (l r : ℝ) :=
  (volume.restrict (Ioc l r)).withDensity (fun x => ENNReal.ofReal (v x))

theorem image (h : Change v a b T) (hl : a ≤ l) (hr : r ≤ b) :
    Measure.map T (weighted v l r) = volume.restrict (Ioc (T l) (T r)) := by
  have : IsFiniteMeasure (weighted v l r) := by
    constructor
    rw [weighted,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (h.toDensity.part hl hr) (Eventually.of_forall h.nonneg)]
    exact ENNReal.ofReal_lt_top
  apply Measure.ext_of_Iic
  intro y
  have hm := h.toDensity.part hl hr
  rw [Measure.map_apply T.continuous.measurable measurableSet_Iic,T.preimage_Iic,
    weighted,withDensity_apply _ measurableSet_Iic,
    ← ofReal_integral_eq_lintegral_ofReal hm.integrableOn (Eventually.of_forall h.nonneg),
    Measure.restrict_restrict measurableSet_Iic,inter_comm,Ioc_inter_Iic,
    Measure.restrict_apply measurableSet_Iic,inter_comm,Ioc_inter_Iic,Real.volume_Ioc]
  rw [← T.apply_symm_apply y,← T.monotone.map_min,T.symm_apply_apply]
  rcases le_total l (min r (T.symm y)) with h₁|h₁
  · rw [h.diff l _ hl h₁ ((min_le_left _ _).trans hr)]
  rw [Ioc_eq_empty_of_le h₁,setIntegral_empty,ENNReal.ofReal_zero,
    eq_comm,ENNReal.ofReal_eq_zero]
  exact sub_nonpos.2 (T.monotone h₁)

theorem change_variables (h : Change v a b T) (hl : a ≤ l) (hr : r ≤ b)
    {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ y in Ioc (T l) (T r), f y) = ∫ x in Ioc l r, v x * f (T x) := by
  rw [← image h hl hr,integral_map T.continuous.measurable.aemeasurable hf.aestronglyMeasurable,
    weighted,integral_withDensity_eq_integral_toReal_smul h.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by dsimp only; rw [ENNReal.toReal_ofReal (h.nonneg x),smul_eq_mul]

theorem inverse (h : Change v a b T) (hx : x ∈ Icc a b) : T.symm x ∈ Icc a b :=
  ⟨by rw [← T.le_iff_le,T.apply_symm_apply,h.start];exact hx.1,
    by rw [← T.le_iff_le,T.apply_symm_apply,h.finish];exact hx.2⟩

theorem close (hv : Density v a b) (hθ : θ ∈ Ioo (0:ℝ) 1)
    (ha : 0 ≤ a) (hb : b ≤ 1) (hx : x ∈ Icc a b) : x-clock hv hθ x ≤ θ := by
  change x-time θ a b v x ≤ θ
  have hn : 0 ≤ cum a b v x := integral_nonneg hv.nonneg
  unfold time
  linarith only [mul_le_mul_of_nonneg_left (hx.2.trans hb) hθ.1.le,
    mul_nonneg hθ.1.le (add_nonneg ha hn)]

end RegularCapacity.Retiming
end
