import RegularCapacity.Entropy.Radii

/-!
# Passage to the exact entropy identity
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Entropy

open MeasureTheory Filter Topology Set
open Columns Projection
variable {a r t x : ℝ} {P : Columns.Path}

theorem shape_lim (x : ℝ) : Tendsto (fun n => shape (rad n) x) atTop (𝓝 (shape 1 x)) := by
  have ht : Tendsto (fun n => state (rad n) x) atTop (𝓝 (state 1 x)) :=
    ((tendsto_const_nhds (x := x)).div rad_lim one_ne_zero |>.const_add 1).div_const 2
  exact ((Real.binEntropy_continuous.tendsto _).comp ht).const_mul (2:ℝ)

theorem eval_lim (M : Law) :
    Tendsto (fun n => M.eval (shape (rad n))) atTop (𝓝 (M.eval (shape 1))) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => 2*Real.log 2)
    (fun n => (cont_shape _).aestronglyMeasurable) (integrable_const _)
    _ (.of_forall shape_lim)
  intro n
  filter_upwards [M.support] with x hx
  have hp := state_range (rad_gt n) hx
  rw [Real.norm_eq_abs,shape,abs_of_nonneg
    (mul_nonneg (by norm_num) (Real.binEntropy_nonneg hp.1.le hp.2.le))]
  exact mul_le_mul_of_nonneg_left Real.binEntropy_le_log_two (by norm_num)

def mass (M : Law) := ∫⁻ x, (ENNReal.ofReal (1-x^2))⁻¹ ∂M.μ

theorem mass_measurable (P : Columns.Path) : Measurable (fun s => mass (P.rate s)) := by
  simp only [mass,law_limit]
  exact Measurable.iSup fun n => (P.measurable _ (cont_weight (rad_gt n))).ennreal_ofReal

theorem eval_mono (M : Law) : Monotone (fun n => ENNReal.ofReal (M.eval (weight (rad n)))) := by
  intro i j hij
  exact ENNReal.ofReal_le_ofReal (integral_mono (M.integrable (cont_weight (rad_gt i)))
    (M.integrable (cont_weight (rad_gt j))) (fun x => weight_mono x hij))

theorem mass_integral (hp : Full P) (hr : r ∈ Icc (0:ℝ) 1) :
    (∫⁻ s in Ioc r 1, mass (P.rate s)) = ENNReal.ofReal ((P.state r).eval (shape 1)) := by
  have hm : Monotone (fun n s => ENNReal.ofReal ((P.rate s).eval (weight (rad n)))) :=
    fun _ _ h s => eval_mono (P.rate s) h
  have ht : Monotone (fun n => ∫⁻ s in Ioc r 1,
      ENNReal.ofReal ((P.rate s).eval (weight (rad n)))) :=
    fun _ _ h => lintegral_mono (hm h)
  simp only [mass,law_limit]
  rw [lintegral_iSup (fun n => (P.measurable _
    (cont_weight (rad_gt n))).ennreal_ofReal) hm]
  apply tendsto_nhds_unique (tendsto_atTop_iSup ht)
  have hend : shape 1 1 = 0 := by norm_num [shape,state]
  have hd := ENNReal.tendsto_ofReal ((eval_lim (P.state r)).sub (shape_lim 1))
  rw [hend,sub_zero] at hd
  apply hd.congr'
  refine .of_forall fun n => ?_
  dsimp only
  rw [← identity hp (rad_gt n) hr]
  exact ofReal_integral_eq_lintegral_ofReal (P.rate_integrable (cont_weight (rad_gt n)) r 1)
    (.of_forall fun _ => integral_nonneg fun _ => (weight_pos (rad_gt _) _).le)

end RegularCapacity.Entropy
end
