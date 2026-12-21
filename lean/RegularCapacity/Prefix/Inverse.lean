import RegularCapacity.Prefix.Speed

/-!
# Continuous inverse of the variance clock on the closed interval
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

include h ha in
theorem clock_image : clock f '' Icc (0:ℝ) 1 = Icc 0 Q := by
  rw [(clock_cont h).continuousOn.image_Icc_of_monotoneOn zero_le_one
    (clock_strict h ha).monotoneOn,clock_zero h,clock_one h]

def convertTime (h : Data a Q f U) (ha : 0 < a) (x : Icc (0:ℝ) 1) : Icc (0:ℝ) Q :=
  ⟨clock f x,(clock_image h ha) ▸ mem_image_of_mem _ x.property⟩

def times (h : Data a Q f U) (ha : 0 < a) : Icc (0:ℝ) 1 ≃o Icc (0:ℝ) Q :=
  StrictMono.orderIsoOfSurjective (convertTime h ha)
    (fun x y hxy => clock_strict h ha x.property y.property hxy) (by
      intro y
      obtain ⟨x,hx,he⟩ := (show (y:ℝ) ∈ clock f '' Icc (0:ℝ) 1 by
        rw [clock_image h ha]; exact y.property)
      exact ⟨⟨x,hx⟩,Subtype.ext he⟩)

def back (h : Data a Q f U) (ha : 0 < a) (t : ℝ) : ℝ :=
  (times h ha).symm (projIcc 0 Q h.range.1.le t)

theorem back_cont : Continuous (back h ha) :=
  continuous_subtype_val.comp ((times h ha).symm.continuous.comp continuous_projIcc)

theorem back_clock (hs : s ∈ Icc (0:ℝ) 1) : back h ha (clock f s) = s := by
  have hx : clock f s ∈ Icc 0 Q := (convertTime h ha ⟨s,hs⟩).property
  rw [back,projIcc_of_mem _ hx]
  exact congrArg Subtype.val ((times h ha).symm_apply_apply ⟨s,hs⟩)

include h ha in
theorem reached (ht : t ∈ Icc 0 Q) : ∃ s ∈ Icc (0:ℝ) 1, clock f s = t := by
  change t ∈ clock f '' Icc (0:ℝ) 1
  rwa [clock_image h ha]

def path (h : Data a Q f U) (ha : 0 < a) : Columns.Path where
  state := (raw h).state ∘ back h ha
  rate := (raw h).rate ∘ back h ha
  continuous _ hp := ((raw h).continuous _ hp).comp (back_cont h ha)
  measurable _ hp := ((raw h).measurable _ hp).comp (back_cont h ha).measurable

theorem path_state (hs : s ∈ Icc (0:ℝ) 1) :
    (path h ha).state (clock f s) = (raw h).state s := by
  simp only [path,Function.comp_apply,back_clock h ha hs]

theorem path_rate (hs : s ∈ Icc (0:ℝ) 1) :
    (path h ha).rate (clock f s) = (raw h).rate s := by
  simp only [path,Function.comp_apply,back_clock h ha hs]

end RegularCapacity.Prefix
end
