import RegularCapacity.Start.Gradient
import RegularCapacity.Split.Floor

/-!
# Uniform Sobolev estimates before first contact
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Start

open MeasureTheory Filter Topology Set
open Columns Flow Connector Retiming
open Smoothing (normal)
open scoped Real
variable {M N K : Law} {P : Columns.Path} {F H : Signal}
variable {x y z r t a b : ℝ} {f g : ℝ → ℝ}

open Smoothing (energy)

structure Smooth (P : Columns.Path) (r c : ℝ) (f : ℝ → ℝ) : Prop extends Graphic P r f where
  diff : Differentiable ℝ f
  cont : Continuous (deriv f)
  mem : MemLp (deriv f) 2 normal
  estimate : energy (deriv f) * c ≤ spent P 0 r

theorem coefficients {u v w : ℝ} (hv : 0 < v) (hw : 0 < w) (h : u^2+v^2=w^2) :
    0 < v/w ∧ (u/w)^2+(v/w)^2=1 ∧ w ≤ u/w*u+v/w*v := by
  refine ⟨div_pos hv hw,?_,?_⟩
  · rw [div_pow,div_pow,← add_div,h,div_self (by positivity)]
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,← sq,← sq,h,sq,
    mul_div_cancel_right₀ _ hw.ne']

theorem smooth {c : ℝ} (hp : Full P) (hr : 0 < r) (hrt : r < t) (ht : t ≤ 1)
    (h₁ : Stationary P 0 r) (h₂ : Stationary P r t) (h₃ : Stationary P 0 t)
    (hc : 0 < c) (hu : c*(t-r) ≤ spent P r t) :
    ∃ f, Smooth P r c f := by
  obtain ⟨F,hf,ef⟩ := Midpoint.exists_link hp le_rfl hr (hrt.le.trans ht) h₁
  obtain ⟨H,hh,eh⟩ := Midpoint.exists_link hp hr.le hrt ht h₂
  have hj : 0 < spent P r t := (mul_pos hc (sub_pos.mpr hrt)).trans_le hu
  have hk : mass P 0 r ^ 2 + mass P r t ^ 2 = mass P 0 t ^ 2 := by
    rw [mass_sq,mass_sq,mass_sq]
    linarith only [split_at P hr.le (hrt.le.trans ht),split_at P hrt.le ht,
      split_at P (hr.trans hrt).le ht]
  have hm : 0 < mass P r t := Real.sqrt_pos.2 hj
  have hn : 0 < mass P 0 t := by
    apply Real.sqrt_pos.2
    rw [← mass_sq,← hk]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hm)
  obtain ⟨hb,he,hs⟩ := coefficients hm hn hk
  let a := mass P 0 r / mass P 0 t
  let b := mass P r t / mass P 0 t
  have hh' : mass P 0 t ≤ a*score (P.state 0) F + b*score (P.state r) H := by
    unfold a b
    rwa [ef,eh]
  obtain ⟨g,hg,hout,ha⟩ := replica hp.2 hf hh h₃ (hr.trans hrt) he hh'
  have hf' := graphic_of_average hp.2 hf ef ha (average_payoff hg hb a)
  refine ⟨average a b g,hf',fun x => (average_deriv hg hb a x).differentiableAt,
    derivative_cont hg hb a,derivative_mem hg hb a,?_⟩
  have hi := gradient hg hb he
  rw [second_moment hout,second_moment hf'.law,hp.moment ⟨hr.le,hrt.le.trans ht⟩,
    hp.moment ⟨(hr.trans hrt).le,ht⟩,div_pow,div_pow,mass_sq P r t,mass_sq P 0 r] at hi
  let d := energy (deriv (average a b g))
  have hd : 0 ≤ d := integral_nonneg fun _ => sq_nonneg _
  have hv : spent P r t * d ≤ spent P 0 r * (t-r) := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div] at hi
    exact (div_le_div_iff_of_pos_right (sq_pos_of_pos hn)).1 hi
  apply le_of_mul_le_mul_right _ (sub_pos.2 hrt)
  exact le_trans (by rw [mul_assoc,mul_comm _ (c*_)]; exact mul_le_mul_of_nonneg_right hu hd) hv

end RegularCapacity.Start
end
