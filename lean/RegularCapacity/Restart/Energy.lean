import RegularCapacity.Restart.Integral

/-!
# Exact mean-square cost on an arbitrary terminal interval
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

theorem estimate_one : estimate w 1 = final w :=
  itoProcessCLM_terminal_eq w.brownian 1 w.brownian.measurable_eval (drift w)

theorem prediction (hs : s ≤ 1) : μ[⇑(final w) | w.F s] =ᵐ[μ] ⇑(estimate w s) := by
  rw [← estimate_one]
  exact itoIntegralProcessGen_isMartingale w.brownian 1 w.brownian.measurable_eval (drift w) hs

theorem zero : estimate w 0 = 0 := Lp.ext
  ((prediction w (by norm_num : (0:NNReal) ≤ 1)).symm.trans
    ((centered w).trans (Lp.coeFn_zero ℝ 2 μ).symm))

theorem difference (hs : s ≤ 1) :
    ‖final w - estimate w s‖^2 = ‖final w‖^2 - ‖estimate w s‖^2 := by
  have hm := w.F.le s
  have hi := Lp.memLp (final w)
  have hsq : Integrable (μ[⇑(final w) | w.F s] ^ 2) μ :=
    (hi.condExp one_le_two).integrable_sq
  have hp := integral_congr_ae (condVar_ae_eq_condExp_sq_sub_sq_condExp hm hi)
  rw [condVar,integral_condExp hm,integral_sub' integrable_condExp hsq,integral_condExp hm] at hp
  rw [MathFin.lp_two_norm_sq,MathFin.lp_two_norm_sq,MathFin.lp_two_norm_sq]
  refine Eq.trans (integral_congr_ae ?_) (hp.trans (congrArg (_ - ·) (integral_congr_ae ?_)))
  · filter_upwards [prediction w hs,Lp.coeFn_sub (final w) (estimate w s)] with ω he hx
    simp only [hx,Pi.sub_apply,Pi.pow_apply,he]
  · filter_upwards [prediction w hs] with ω he
    simp only [Pi.pow_apply,he]

theorem cumulative (hs : s ≤ 1) :
    ‖estimate w s‖^2 = ∫ x in Ioc 0 (s:ℝ), power (drift w) x := by
  have he := (itoProcessCLM_norm_sq w.brownian hs w.brownian.measurable_eval (drift w)).trans
    (band_real (by positivity) hs (bounded w))
  rw [NNReal.coe_zero,intervalIntegral.integral_of_le s.coe_nonneg] at he
  exact he

theorem cost (hs : s ≤ 1) :
    ‖final w - estimate w s‖^2 = ∫ x in Ioc (s:ℝ) 1, power (drift w) x := by
  have hs' : (s:ℝ) ≤ 1 := by exact_mod_cast hs
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (power_integrable (drift w))
  rw [difference w hs,← estimate_one w,cumulative w le_rfl,cumulative w hs,NNReal.coe_one,
    ← Ioc_union_Ioc_eq_Ioc s.coe_nonneg hs',setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
      measurableSet_Ioc (hi.mono_set (Ioc_subset_Ioc le_rfl hs'))
        (hi.mono_set (Ioc_subset_Ioc s.coe_nonneg le_rfl)),add_sub_cancel_left]

end RegularCapacity.Restart
end
