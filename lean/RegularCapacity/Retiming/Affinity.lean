import RegularCapacity.Retiming.Mixture

/-!
# Joint concavity in state and variance-weighted rate laws
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Retiming

open MeasureTheory Filter Topology Set
open Columns Projection
variable {a b l r x y θ : ℝ} {v w : ℝ → ℝ} {P Q : Columns.Path}
variable (hv : Density v a b) (hθ : θ ∈ Ioo (0:ℝ) 1)
include hv hθ

theorem affinity (P Q : Columns.Path) (x : ℝ) :
    ((1-θ)*P.h x + θ*(Real.sqrt (v x)*Q.h x))^2 ≤
      speed θ v x * (mixed P Q hv hθ).h x ^ 2 := by
  rw [← div_le_iff₀' (speed_pos hv hθ x)]
  apply (formula _ _).2
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨hf,c,hc,C,hb⟩ := hz
  have hp (x) := hc.trans_le (hb x).1
  have hi : Continuous (fun x => (z x)⁻¹) := hf.inv₀ fun x => (hp x).ne'
  let g := fun x => (z x)⁻¹
  change _ ≤ ((P.state x).mix (Q.state x) (Ioo_subset_Icc_self hθ)).eval z *
    ((P.rate x).mix (Q.rate x) (proportion hv hθ x)).eval g
  rw [div_le_iff₀' (speed_pos hv hθ x),Law.mix_eval _ _ _ hf,Law.mix_eval _ _ _ hi,
    mul_left_comm (speed _ _ _),distribute hv hθ]
  apply mix_sq (Ioo_subset_Icc_self hθ) (integral_nonneg fun x => (hp x).le)
    (integral_nonneg fun x => (inv_pos.mpr (hp x)).le)
    (integral_nonneg fun x => (hp x).le)
    (mul_nonneg (hv.nonneg _) (integral_nonneg fun x => (inv_pos.mpr (hp x)).le))
  · exact trial_bound _ _ ⟨hf,c,hc,C,hb⟩
  · rw [mul_pow,Real.sq_sqrt (hv.nonneg _),mul_left_comm _ (v x)]
    exact mul_le_mul_of_nonneg_left (trial_bound _ _ ⟨hf,c,hc,C,hb⟩) (hv.nonneg _)

theorem better (P Q : Columns.Path) (x : ℝ)
    (h : P.h x ^ 2 ≤ v x * Q.h x ^ 2) :
    P.h x ^ 2 ≤ speed θ v x * (mixed P Q hv hθ).h x ^ 2 := by
  have he : P.h x ≤ Real.sqrt (v x)*Q.h x := by
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (Q.range _).1)
    rwa [mul_pow,Real.sq_sqrt (hv.nonneg _)]
  apply le_trans _ (affinity hv hθ P Q x)
  apply pow_le_pow_left₀ (P.range x).1
  linarith only [mul_le_mul_of_nonneg_left he hθ.1.le]

theorem strictly_better (P Q : Columns.Path) (x : ℝ)
    (h : P.h x ^ 2 < v x * Q.h x ^ 2) :
    P.h x ^ 2 < speed θ v x * (mixed P Q hv hθ).h x ^ 2 := by
  have he : P.h x < Real.sqrt (v x)*Q.h x := by
    apply lt_of_not_ge
    intro hh
    have hh' := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (Q.range _).1) hh 2
    rw [mul_pow,Real.sq_sqrt (hv.nonneg _)] at hh'
    exact h.not_ge hh'
  apply lt_of_lt_of_le _ (affinity hv hθ P Q x)
  apply pow_lt_pow_left₀ _ (P.range x).1 two_ne_zero
  linarith only [mul_lt_mul_of_pos_left he hθ.1]

end RegularCapacity.Retiming
end
