import RegularCapacity.Restart.Energy

/-!
# From a progressive volatility bound to an entire family of continuation budgets
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Restart

open MeasureTheory Filter Topology Set
open ProbabilityTheory Predictable MathFin.ItoIntegralL2
open MathFin.FilteredIto.CommonPredictable MathFin.FilteredIto.CommonProcessGeneral
open scoped Real
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {a Q : ℝ} {f U : ℝ → ℝ} {s : NNReal}
variable (w : Continuation.Witness μ a Q f U)

theorem power_eq :
    ∀ᵐ x : NNReal ∂timeMeasureT 1, power (drift w) (x : ℝ) =
      ∫ ω, (1-w.sigma x ω)^2 ∂μ := by
  have he : ∀ᵐ z ∂(timeMeasureT 1).prod μ, reaction (drift w) z = w.sigma z.1 z.2 - 1 :=
    ae_of_ae_trim w.F.predictable_le_prod ((reaction_eq (bounded w)).trans (representative w))
  filter_upwards [Measure.ae_ae_of_ae_prod he] with x hx
  rw [power,Real.toNNReal_coe]
  apply integral_congr_ae
  filter_upwards [hx] with ω hω
  rw [hω,← neg_sub,neg_sq]

theorem pointwise (ha : 0 ≤ a) :
    ∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) 1), a * power (drift w) x ≤ w.columns.h x ^ 2 := by
  have hb := w.budget
  rw [← Carry.time_law] at hb ⊢
  have hm := measurableEmbedding_nnrealCoe
  refine (ae_map_iff hm.measurable.aemeasurable
    (measurableSet_le (measurable_const.mul (power_meas (drift w))) w.columns.sq_measurable)).mpr ?_
  filter_upwards [ae_of_ae_map hm.measurable.aemeasurable hb,power_eq w] with s hs he
  rw [Real.toNNReal_coe,← Real.sqrt_mul ha,Real.sqrt_le_iff] at hs
  rw [Pi.mul_apply,he]
  exact hs.2

theorem budget (ha : 0 ≤ a) (hs : s ≤ 1) :
    a * ‖final w - estimate w s‖^2 ≤ Projection.capacityAt w.columns.h s := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (power_integrable (drift w))
  have hi' := Ioc_subset_Ioc s.coe_nonneg (le_refl (1:ℝ))
  rw [cost w hs,← integral_const_mul]
  exact integral_mono_ae ((hi.mono_set hi').const_mul _) (w.columns.integrable_sq _ _)
    ((pointwise w ha).filter_mono (ae_mono (Measure.restrict_mono hi' le_rfl)))

theorem total (ha : 0 ≤ a) : a * ‖final w‖^2 ≤ Projection.capacityAt w.columns.h 0 := by
  simpa only [zero w,sub_zero,NNReal.coe_zero] using budget w ha (by norm_num : (0:NNReal) ≤ 1)

end RegularCapacity.Restart
end
