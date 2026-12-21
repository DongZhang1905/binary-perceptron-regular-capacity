import RegularCapacity.Continuation.Column

/-!
# Restoring the time scale of a normalized continuation
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Splice

open MeasureTheory Filter Topology Set
open Columns Projection
open Continuation (time)
variable {a Q t s : ℝ} {P : Columns.Path} {f U : ℝ → ℝ}

def relative (Q t : ℝ) := (t-Q)/(1-Q)

theorem relative_time (hq : Q < 1) (s : ℝ) : relative Q (time Q s) = s := by
  rw [relative,Continuation.time,add_sub_cancel_left,mul_div_cancel_left₀ _ (sub_pos.mpr hq).ne']

theorem time_relative (hq : Q < 1) (t : ℝ) : time Q (relative Q t) = t := by
  rw [relative,Continuation.time,mul_div_cancel₀ _ (sub_pos.mpr hq).ne',add_sub_cancel]

theorem relative_mem (hq : Q < 1) (ht : t ∈ Icc Q 1) : relative Q t ∈ Icc (0:ℝ) 1 :=
  ⟨div_nonneg (sub_nonneg.2 ht.1) (sub_nonneg.2 hq.le),
    (div_le_one (sub_pos.mpr hq)).2 (sub_le_sub_right ht.2 _)⟩

theorem cont (Q : ℝ) : Continuous (relative Q) := (continuous_id.sub continuous_const).div_const _

def suffix (P : Columns.Path) (Q : ℝ) : Columns.Path where
  state := P.state ∘ relative Q
  rate := P.rate ∘ relative Q
  continuous _ h := (P.continuous _ h).comp (cont Q)
  measurable _ h := (P.measurable _ h).comp (cont Q).measurable

theorem suffix_state (P : Columns.Path) (Q : ℝ) : (suffix P Q).state Q = P.state 0 := by
  simp [suffix,relative]

theorem suffix_evolves (hq : Q < 1) (hp : Control P) (hr : (P.state 0).remaining = 1-Q) :
    Evolves (suffix P Q) 1 Q 1 := by
  intro T t ht
  have hs := relative_mem hq ht
  have he := hp T (relative Q t) hs
  rw [hr] at he
  have hi := Continuation.scaled hq hs.1 (fun x => ((suffix P Q).rate x).eval T.dd)
  simp only [suffix,Function.comp_apply,relative_time hq,Continuation.time_zero,time_relative hq] at hi
  rw [suffix_state]
  change (P.state (relative Q t)).eval T.f - (P.state 0).eval T.f =
    1/2 * ∫ x in Ioc Q t, (P.rate (relative Q x)).eval T.dd
  rw [he,← hi]
  ring

theorem suffix_budget (P : Columns.Path) (hq : Q < 1) (hs : s ≤ 1) :
    capacityAt (suffix P Q).h (time Q s) = (1-Q)*capacityAt P.h s := by
  rw [← Continuation.capacity _ hq hs]
  have he : Continuation.tail (suffix P Q) Q = P := by
    cases P
    simp [Continuation.tail,suffix,Function.comp_def,relative_time hq]
  rw [he]

end RegularCapacity.Splice
end
