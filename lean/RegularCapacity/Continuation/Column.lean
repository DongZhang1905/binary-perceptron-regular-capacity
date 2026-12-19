import RegularCapacity.Split.Necessary

/-!
# Rescaling the column path beyond the first tight time
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Continuation

open MeasureTheory Filter Topology Set
open Columns Projection Retiming
open scoped Real
variable {P : Columns.Path} {q s t r : ℝ}

def time (q u : ℝ) := q + (1-q)*u

theorem time_zero (q : ℝ) : time q 0 = q := by simp [time]
theorem time_one (q : ℝ) : time q 1 = 1 := by unfold time; ring

theorem time_strict (hq : q < 1) : StrictMono (time q) := by
  intro s t h
  exact add_lt_add_right (mul_lt_mul_of_pos_left h (sub_pos.2 hq)) _

theorem times (hq : q < 1) (ht : t ∈ Icc (0:ℝ) 1) : time q t ∈ Icc q 1 := by
  simpa only [time_zero,time_one] using (time_strict hq).monotone.mapsTo_Icc ht

theorem continuous_time (q : ℝ) : Continuous (time q) := by unfold time; fun_prop

def tail (P : Columns.Path) (q : ℝ) : Columns.Path where
  state := P.state ∘ time q
  rate := P.rate ∘ time q
  continuous _ h := (P.continuous _ h).comp (continuous_time q)
  measurable _ h := (P.measurable _ h).comp (continuous_time q).measurable

theorem start (P : Columns.Path) (q : ℝ) : (tail P q).state 0 = P.state q := by
  simp [tail,time_zero]

theorem scaled (hq : q < 1) (hst : s ≤ t) (f : ℝ → ℝ) :
    (1-q) * (∫ u in Ioc s t, f (time q u)) = ∫ x in Ioc (time q s) (time q t), f x := by
  rw [← intervalIntegral.integral_of_le hst,
    ← intervalIntegral.integral_of_le ((time_strict hq).monotone hst)]
  unfold time
  rw [intervalIntegral.integral_comp_add_mul f (sub_pos.2 hq).ne' q,smul_eq_mul,
    mul_inv_cancel_left₀ (sub_pos.2 hq).ne']

theorem spent_eq (P : Columns.Path) (hq : q < 1) (hst : s ≤ t) :
    (1-q)*spent (tail P q) s t = spent P (time q s) (time q t) :=
  scaled hq hst (fun x => P.h x^2)

theorem capacity (P : Columns.Path) (hq : q < 1) (ht : t ≤ 1) :
    (1-q)*capacityAt (tail P q).h t = capacityAt P.h (time q t) := by
  have he := spent_eq P hq ht
  rw [time_one] at he
  exact he

theorem increment (hp : Full P) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) (T : Test) :
    (P.state t).eval T.f - (P.state s).eval T.f =
      1/2 * (∫ x in Ioc s t, (P.rate x).eval T.dd) := by
  have h₁ := hp.1 T s ⟨hs,hst.trans ht⟩
  have h₂ := hp.1 T t ⟨hs.trans hst,ht⟩
  rw [Law.remaining,hp.2,sub_zero] at h₁ h₂
  have hu : Ioc 0 t = Ioc 0 s ∪ Ioc s t := (Ioc_union_Ioc_eq_Ioc hs hst).symm
  rw [hu,setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    (P.rate_integrable T.continuous _ _) (P.rate_integrable T.continuous _ _)] at h₂
  linarith

theorem remaining (hp : Full P) (hq : q ∈ Ico (0:ℝ) 1) :
    ((tail P q).state 0).remaining = 1-q := by
  rw [start,Law.remaining,hp.moment ⟨hq.1,hq.2.le⟩]

theorem control (hp : Full P) (hq : q ∈ Ico (0:ℝ) 1) : Control (tail P q) := by
  intro T t ht
  have hu := times hq.2 ht
  have he := increment hp hq.1 hu.1 hu.2 T
  have hs := scaled hq.2 ht.1 (fun x => (P.rate x).eval T.dd)
  rw [time_zero] at hs
  rw [remaining hp hq,start]
  change (P.state (time q t)).eval T.f - (P.state q).eval T.f =
    (1-q)/2 * ∫ u in Ioc 0 t, (P.rate (time q u)).eval T.dd
  rw [he,← hs]
  ring

end RegularCapacity.Continuation
end
