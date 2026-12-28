import RegularCapacity.Slide.Average
import RegularCapacity.Warp.Deviation

/-!
# A deterministic reversal of the driving noise on a measurable set
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Warp

open MeasureTheory Filter Topology Set
open Projection (TimeChange)
open ScalarClock
open scoped InnerProductSpace
variable {r s t : ℝ} {p u v : ℝ → ℝ}
open Noise (Space Early head)
variable (C : Clock)

variable (u : Space)

def phase (t : ℝ) : ℝ := if 0 ≤ u t then 1 else -1

theorem phase_meas : Measurable (phase u) :=
  Measurable.ite (measurableSet_le measurable_const (Lp.stronglyMeasurable u).measurable)
    measurable_const measurable_const

theorem phase_abs (t : ℝ) : phase u t * u t = |u t| := by
  by_cases h : 0 ≤ u t
  · simp [phase,h,abs_of_nonneg h]
  simp [phase,h,abs_of_neg (lt_of_not_ge h)]

theorem phase_sq (t : ℝ) : phase u t ^ 2 = 1 := by
  unfold phase
  split <;> norm_num

theorem phase_mem (v : Space) : MemLp (fun r => phase u r * v r) 2 timeMeasure := by
  have hm : Measurable (fun r => phase u r * v r) := (phase_meas u).mul (Lp.stronglyMeasurable v).measurable
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  simp only [mul_pow,phase_sq,one_mul]
  exact (Lp.memLp v).integrable_sq

def change (v : Space) : Space := (phase_mem u v).toLp _

theorem change_ae (v : Space) : ⇑(change u v) =ᵐ[timeMeasure] fun r => phase u r * v r :=
  MemLp.coeFn_toLp _

def flip : Space →ₗᵢ[ℝ] Space where
  toFun := change u
  map_add' v w := by
    apply Lp.ext
    filter_upwards [change_ae u (v+w),Lp.coeFn_add (change u v) (change u w),
      change_ae u v,change_ae u w,Lp.coeFn_add v w] with r hr ht hv hw hh
    rw [hr,ht,Pi.add_apply,hv,hw,hh,Pi.add_apply,mul_add]
  map_smul' c v := by
    apply Lp.ext
    filter_upwards [change_ae u (c • v),Lp.coeFn_smul c (change u v),
      change_ae u v,Lp.coeFn_smul c v] with r hr ht hv hh
    erw [hr,ht,Pi.smul_apply,hv,hh,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_left_comm]
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [Projection.norm_sq,Projection.norm_sq]
    apply integral_congr_ae
    filter_upwards [change_ae u v] with r hr
    erw [hr,mul_pow,phase_sq,one_mul]

theorem flip_ae (v : Space) : ⇑(flip u v) =ᵐ[timeMeasure] fun r => phase u r * v r :=
  change_ae u v

theorem flip_twice (v : Space) : flip u (flip u v) = v := by
  apply Lp.ext
  filter_upwards [flip_ae u (flip u v),flip_ae u v] with r hr ht
  rw [hr,ht,← mul_assoc,← sq,phase_sq,one_mul]

theorem flip_onto : Function.Surjective (flip u) := fun v => ⟨flip u v,flip_twice u v⟩

theorem flip_initial {v : Space} (hv : Early t v) : Early t (flip u v) := by
  filter_upwards [flip_ae u v,hv] with r hr ht
  intro h
  rw [hr,ht h,mul_zero]

theorem flip_abs : ⇑(flip u u) =ᵐ[timeMeasure] fun r => |u r| :=
  (flip_ae u u).trans (Eventually.of_forall (phase_abs u))

theorem flip_error (w : Space) : error w (flip u u) ≤ error w u := by
  apply integral_mono_ae (gap_integrable (Lp.memLp _) (Lp.memLp _))
    (gap_integrable (Lp.memLp _) (Lp.memLp _))
  filter_upwards [flip_abs u] with r hr
  rw [gap,gap,hr]
  exact pow_le_pow_left₀ (le_max_right _ _)
    (max_le_max (sub_le_sub_left (le_abs_self (u r)) (w r)) le_rfl) _

end RegularCapacity.Warp
end
