import RegularCapacity.Gaussian.Cover

/-!
# Recovering the operator norm from a finite set of bilinear tests
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Gaussian

open MeasureTheory Filter Topology Set


open scoped InnerProductSpace
variable {ι κ : Type*} [Fintype ι] [Fintype κ] {u : ℝ}

theorem norming {w : Space ι} (hw : w ≠ 0) :
    ∃ y : Space ι, ‖y‖ = 1 ∧ ⟪y,w⟫_ℝ = ‖w‖ := by
  have hp := (norm_pos_iff.mpr hw)
  refine ⟨‖w‖⁻¹ • w,?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ‖w‖⁻¹),inv_mul_cancel₀ hp.ne']
  rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
  field_simp

theorem inner_est (T : Space κ →L[ℝ] Space ι) {x : Space κ} {y : Space ι}
    {a b : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) :
    ⟪y,T x⟫_ℝ ≤ b*(‖T‖*a) := by
  exact (le_abs_self _).trans ((abs_real_inner_le_norm y _).trans
    (mul_le_mul hy ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _)))
      (norm_nonneg _) ((norm_nonneg _).trans hy)))

theorem finite_op (S : Cover ι) (U : Cover κ) (T : Space κ →L[ℝ] Space ι) (hu : 0 ≤ u)
    (he : ∀ y ∈ S.points, ∀ x ∈ U.points, |⟪y,T x⟫_ℝ| ≤ u) : ‖T‖ ≤ 2*u := by
  have h : ‖T‖ ≤ u+‖T‖/2 := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro x hx
    by_cases hz : T x = 0
    · rw [hz,norm_zero]; positivity
    obtain ⟨y,hy,hw⟩ := norming hz
    obtain ⟨z,hz',h₁⟩ := S.close y hy.le
    obtain ⟨v,hv,h₂⟩ := U.close x hx.le
    have hh := inner_est T hx.le h₁
    have hh' := inner_est T h₂ (S.inside z hz')
    rw [inner_sub_left] at hh
    rw [map_sub,inner_sub_right] at hh'
    linarith only [hh,hh',hw,(le_abs_self _).trans (he z hz' v hv)]
  linarith

end RegularCapacity.Gaussian
end
