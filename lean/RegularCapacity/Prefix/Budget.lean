import RegularCapacity.Prefix.Substitution

/-!
# Column budgets for arbitrary initialization data
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Prefix

open MeasureTheory Filter Topology Set
open Smoothing Start Split Columns
open scoped Real
variable {a b Q s t v : ℝ} {f U p : ℝ → ℝ}
variable (h : Data a Q f U)
variable (ha : 0 < a)

theorem initial : ((path h ha).state 0).moment = 0 := by
  have hz := path_state h ha (left_mem_Icc.mpr zero_le_one)
  rw [clock_zero h] at hz
  rw [hz]
  exact (state_moment h 0).trans (clock_zero h)

theorem terminal : MeasurePreserving f normal ((path h ha).state Q).μ := by
  have he := path_state h ha (right_mem_Icc.mpr zero_le_one)
  rw [clock_one h] at he
  refine ⟨(Poincare.continuous h.absolute).measurable,?_⟩
  rw [he]
  change normal.map f = normal.map (profile f 1)
  rw [profile_one]

theorem budget (hs : s ∈ Icc (0:ℝ) 1) :
    (1-s) * covariance f ^ 2 ≤ Retiming.spent (path h ha) (clock f s) Q := by
  obtain ⟨hi,he⟩ := substitution h hs.1 hs.2 le_rfl (fun x => (path h ha).h x^2)
    ((path h ha).integrable_sq _ _)
  rw [clock_one h] at he
  have hc : (1-s) * covariance f ^ 2 = ∫ _ in Ioc s (1:ℝ), covariance f ^ 2 := by
    rw [setIntegral_const,Real.volume_real_Ioc,max_eq_left (sub_nonneg.2 hs.2),smul_eq_mul]
  rw [Retiming.spent,hc,← he]
  refine integral_mono_ae (integrable_const _) hi ?_
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hx' : x ∈ Ico (0:ℝ) 1 := ⟨hs.1.trans hx.1.le,hx.2⟩
  have hx'' : x ∈ Icc (0:ℝ) 1 := ⟨hx'.1,hx'.2.le⟩
  simp only [Columns.Path.h,path_state h ha hx'',path_rate h ha hx'']
  exact floor h hx'

theorem total : a * energy (displacement Q U) ≤ Retiming.spent (path h ha) 0 Q := by
  have he := budget h ha (left_mem_Icc.mpr zero_le_one)
  rw [clock_zero h,sub_zero,one_mul] at he
  exact h.total.trans he

theorem tail_cost (ht : t ∈ Icc 0 Q) (hv : v ∈ Icc (0:ℝ) 1) (he : t = Q*(1-v^2)) :
    a * variance (displacement Q U) v ≤ Retiming.spent (path h ha) t Q := by
  obtain ⟨s,hs,rfl⟩ := reached h ha ht
  exact (remaining h ha.le hs hv he).trans (budget h ha hs)

end RegularCapacity.Prefix
end
