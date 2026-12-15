import RegularCapacity.Heat.Growth

/-!
# Local control on the open half-plane of positive variances
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Heat

open MeasureTheory Filter Topology Set
open ProbabilityTheory
open scoped Real
variable {t x y d L z u : ℝ} {f : ℝ → ℝ}

theorem bound0 : Controlled k := by
  intro d L t x hd ht hu hx y
  have h := kernel_bound hd ht hu hx y
  apply h.trans
  apply le_mul_of_one_le_left ((norm_nonneg _).trans h)
  have hp := hd.trans_le ht
  exact le_trans (by linarith only [sq_nonneg ((y-x)/t),inv_nonneg.mpr hp.le]) (polynomial hd ht hx y)

theorem bound1 : Controlled kx := by
  intro d L t x hd ht hu hx y
  rw [kx,norm_mul,Real.norm_eq_abs]
  have hp := hd.trans_le ht
  have hm := kernel_bound hd ht hu hx y
  refine mul_le_mul (le_trans ?_ (polynomial hd ht hx y)) hm (norm_nonneg _) ?_
  · rw [abs_le]
    constructor <;> nlinarith [inv_nonneg.mpr hp.le]
  exact le_trans (by linarith only [sq_nonneg ((y-x)/t),inv_nonneg.mpr hp.le]) (polynomial hd ht hx y)

theorem bound2 : Controlled kxx := by
  intro d L t x hd ht hu hx y
  rw [kxx,norm_mul,Real.norm_eq_abs]
  have hp := hd.trans_le ht
  have hm := kernel_bound hd ht hu hx y
  refine mul_le_mul (le_trans ?_ (polynomial hd ht hx y)) hm (norm_nonneg _) ?_
  · rw [abs_le]; constructor <;> nlinarith [inv_nonneg.mpr hp.le]
  exact le_trans (by linarith only [sq_nonneg ((y-x)/t),inv_nonneg.mpr hp.le]) (polynomial hd ht hx y)

def kt (t x y : ℝ) := kxx t x y/2

theorem boundT : Controlled kt := by
  intro d L t x hd ht hu hx y
  rw [kt,norm_div,Real.norm_ofNat]
  linarith only [bound2 hd ht hu hx y,norm_nonneg (kxx t x y)]

structure Regular (p : ℝ → ℝ → ℝ → ℝ) : Prop where
  dominates : Controlled p
  measurable : ∀ t x, Measurable (p t x)
  cont : ∀ t x y, 0 < t → ContinuousAt (fun z : ℝ × ℝ => p z.1 z.2 y) (t,x)

theorem heat0 : Regular k := by
  refine ⟨bound0,fun t x => by unfold k;fun_prop,?_⟩
  intro t x y ht
  unfold k
  fun_prop (disch := simp; positivity)

theorem heat1 : Regular kx := by
  refine ⟨bound1,fun t x => by unfold kx k;fun_prop,?_⟩
  intro t x y ht
  unfold kx k
  fun_prop (disch := simp; positivity)

theorem heat2 : Regular kxx := by
  refine ⟨bound2,fun t x => by unfold kxx k;fun_prop,?_⟩
  intro t x y ht
  unfold kxx k
  fun_prop (disch := simp; positivity)

theorem heatT : Regular kt := by
  refine ⟨boundT,fun t x => by unfold kt kxx k;fun_prop,?_⟩
  intro t x y ht
  exact (heat2.cont t x y ht).div_const _

end RegularCapacity.Heat
end
