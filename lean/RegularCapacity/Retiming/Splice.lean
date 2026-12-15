import RegularCapacity.Retiming.Arc

/-!
# Replacing a column path between two matching laws
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Retiming

open MeasureTheory Filter Topology Set
open Columns Projection
variable {a b l r x y θ : ℝ} {v w : ℝ → ℝ} {P Q : Columns.Path}
variable {T : ℝ ≃o ℝ}

structure Patch (P Q R : Columns.Path) (a b : ℝ) : Prop where
  full : Full R
  left : ∀ x < a, R.h x = P.h x
  middle : ∀ x ∈ Ico a b, R.h x = Q.h x
  right : ∀ x ≥ b, R.h x = P.h x

theorem splice (hp : Full P) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hl : Meets P Q a) (hr : Meets Q P b) (hq : Evolves Q 1 a b) :
    ∃ R, Patch P Q R a b := by
  have hm : Meets P (Columns.join hr) a := by
    intro f hf
    exact (hl f hf).trans (hr.before hab hf).symm
  have he : Evolves (Columns.join hr) 1 a 1 :=
    hr.evolves ⟨hab,hb⟩ hq (subinterval hp (ha.trans hab) le_rfl)
  refine ⟨Columns.join hm,hm.full ⟨ha,hab.trans hb⟩ (subinterval hp le_rfl (hab.trans hb)) hp.2 he,?_,?_,?_⟩
  · intro x hx
    simp only [Columns.Path.h,Columns.join,ite_eq_right hx.not_ge]
  · intro x hx
    rw [hm.after hx.1]
    simp only [Columns.Path.h,Columns.join,ite_eq_right hx.2.not_ge]
  intro x hx
  rw [hm.after (hab.trans hx),hr.after hx]

variable {R : Columns.Path}

def spent (P : Columns.Path) (l r : ℝ) := ∫ s in Ioc l r, P.h s^2

theorem split_at (P : Columns.Path) (h : l ≤ r) (hr : r ≤ 1) :
    capacityAt P.h l = spent P l r + capacityAt P.h r := by
  rw [capacityAt,← Ioc_union_Ioc_eq_Ioc h hr,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (P.integrable_sq _ _) (P.integrable_sq _ _)]
  rfl

theorem spent_le (P : Columns.Path) (h : l ≤ r) : spent P l r ≤ r-l := by
  have hh : spent P l r ≤ ∫ _ in Ioc l r, (1:ℝ) := by
    apply integral_mono (P.integrable_sq l r) (integrable_const _)
    intro t
    change P.h t ^ 2 ≤ 1
    nlinarith [(P.range t).1,(P.range t).2]
  simpa only [setIntegral_const,smul_eq_mul,mul_one,Real.volume_real_Ioc,max_eq_left (sub_nonneg.2 h)]
    using hh

theorem capacity_lipschitz (P : Columns.Path) (hl : l ≤ 1) (hr : r ≤ 1) :
    capacityAt P.h l ≤ capacityAt P.h r + max 0 (r-l) := by
  rcases le_total l r with h|h
  · rw [split_at P h hr,max_eq_right (sub_nonneg.2 h),add_comm]
    exact add_le_add le_rfl (spent_le P h)
  rw [split_at P h hl,max_eq_left (sub_nonpos.2 h),add_zero]
  exact le_add_of_nonneg_left (integral_nonneg (fun t => sq_nonneg _))

theorem Patch.tail (h : Patch P Q R a b) (hr : b ≤ r) : capacityAt R.h r = capacityAt P.h r := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [h.right t (hr.trans ht.1.le)]

theorem Patch.inside (h : Patch P Q R a b) (hx : x ∈ Icc a b) (hb : b ≤ 1) :
    capacityAt R.h x = spent Q x b + capacityAt P.h b := by
  rw [split_at R hx.2 hb,h.tail le_rfl]
  congr 1
  rw [spent,spent,integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [h.middle t ⟨hx.1.trans ht.1.le,ht.2⟩]

theorem Patch.prefix (h : Patch P Q R a b) (hx : x ≤ a) (ha : a ≤ 1) :
    capacityAt R.h x = spent P x a + capacityAt R.h a := by
  rw [split_at R hx ha]
  congr 1
  rw [spent,spent,integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [h.left t ht.2]

end RegularCapacity.Retiming
end
