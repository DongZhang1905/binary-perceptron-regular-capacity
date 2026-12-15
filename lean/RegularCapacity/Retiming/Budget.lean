import RegularCapacity.Retiming.Affinity
import RegularCapacity.Retiming.Splice

/-!
# Remaining budgets after mixing and restoring the clock
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Retiming

open MeasureTheory Filter Topology Set
open Columns Projection
variable {a b l r x y θ : ℝ} {v w : ℝ → ℝ} {P Q : Columns.Path}
variable {T : ℝ ≃o ℝ}

def score (P : Columns.Path) (v : ℝ → ℝ) (x : ℝ) := v x * P.h x ^ 2

theorem score_integrable (P : Columns.Path) (hv : Density v a b) (hl : a ≤ l) (hr : r ≤ b) :
    IntegrableOn (score P v) (Ioc l r) := by
  refine (hv.part hl hr).mono_nonneg (hv.measurable.mul P.sq_measurable).aestronglyMeasurable
    (Eventually.of_forall fun _ => mul_nonneg (hv.nonneg _) (sq_nonneg _)) ?_
  apply Eventually.of_forall
  intro x
  apply mul_le_of_le_one_right (hv.nonneg x)
  nlinarith [(P.range x).1,(P.range x).2]

theorem score_reindex (P : Columns.Path) (h : Change v a b T) (hl : a ≤ l) (hr : r ≤ b) :
    spent (reindex P T) (T l) (T r) = ∫ x in Ioc l r, score P v x := by
  rw [spent,change_variables h hl hr (reindex P T).sq_measurable]
  simp only [score,Columns.Path.h,reindex,T.symm_apply_apply]

def gain (P Q : Columns.Path) (hv : Density v a b) (hθ : θ ∈ Ioo (0:ℝ) 1) :=
  score (mixed P Q hv hθ) (speed θ v)

theorem gain_floor (P Q : Columns.Path) (hv : Density v a b)
    (hθ : θ ∈ Ioo (0:ℝ) 1) (x : ℝ) :
    P.h x ^ 2-2*θ ≤ gain P Q hv hθ x := by
  have hn : 0 ≤ (1-θ)*P.h x := mul_nonneg (sub_nonneg.2 hθ.2.le) (P.range _).1
  have hh : 0 ≤ θ*(Real.sqrt (v x)*Q.h x) :=
    mul_nonneg hθ.1.le (mul_nonneg (Real.sqrt_nonneg _) (Q.range _).1)
  have he : P.h x ^ 2 ≤ 1 := by nlinarith [(P.range x).1,(P.range x).2]
  apply le_trans _ (affinity hv hθ P Q x)
  apply le_trans _ (pow_le_pow_left₀ hn (le_add_of_nonneg_right hh) 2)
  linarith only [mul_le_mul_of_nonneg_left he hθ.1.le,sq_nonneg (θ*P.h x)]

theorem gain_integrable (P Q : Columns.Path) (hv : Density v a b)
    (hθ : θ ∈ Ioo (0:ℝ) 1) (hl : a ≤ l) (hr : r ≤ b) :
    IntegrableOn (gain P Q hv hθ) (Ioc l r) :=
  score_integrable _ (speed_density hv hθ) hl hr

theorem spent_bound (P Q : Columns.Path) (hv : Density v a b)
    (hθ : θ ∈ Ioo (0:ℝ) 1) (ha : 0 ≤ a) (hb : b ≤ 1) (hx : x ∈ Icc a b) :
    spent P x b ≤ (∫ u in Ioc x b, gain P Q hv hθ u) + 2*θ := by
  have hi := gain_integrable P Q hv hθ hx.1 le_rfl
  have h : spent P x b ≤ ∫ u in Ioc x b, gain P Q hv hθ u + 2*θ :=
    integral_mono (P.integrable_sq _ _) (hi.add (integrable_const _))
      fun u => sub_le_iff_le_add.1 (gain_floor P Q hv hθ u)
  rw [integral_add hi (integrable_const _),setIntegral_const,Real.volume_real_Ioc,
    max_eq_left (sub_nonneg.2 hx.2),smul_eq_mul] at h
  exact h.trans (add_le_add le_rfl (mul_le_of_le_one_left
    (mul_nonneg (by norm_num) hθ.1.le) (by linarith [hx.1])))

end RegularCapacity.Retiming
end
