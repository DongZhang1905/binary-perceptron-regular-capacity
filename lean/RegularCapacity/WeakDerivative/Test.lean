import RegularCapacity.WeakDerivative.Window

/-!
# Weak derivatives and comparison of smooth local averages
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.WeakDerivative

open MeasureTheory Filter Topology Set
open Smoothing (normal energy)
open scoped ContDiff
variable {f g p F : ℝ → ℝ} {a b l r x y u v c : ℝ}

/-- Distributional differentiation tested on smooth compactly supported functions,
with integration over an interval containing the support. -/
def IsWeak (f g : ℝ → ℝ) : Prop :=
  ∀ a b : ℝ, a < b → ∀ p : ℝ → ℝ, ContDiff ℝ ∞ p →
    (∀ x ≤ a, p x = 0) → (∀ x ≥ b, p x = 0) →
    (∫ x in a..b, f x * deriv p x) = -(∫ x in a..b, g x * p x)

theorem of_absolute (hf : ∀ a b, AbsolutelyContinuousOnInterval f a b)
    (he : deriv f =ᵐ[volume] g) : IsWeak f g := by
  intro a b _ p hp hl hr
  have hp' : ContDiff ℝ 1 p := hp.of_le (by simp)
  rw [(hf a b).integral_mul_deriv_eq_deriv_mul hp'.contDiffOn.absolutelyContinuousOnInterval,
    hr _ le_rfl,hl _ le_rfl,mul_zero,mul_zero,sub_zero,zero_sub]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [he] with x hx
  intro _
  rw [hx]

theorem subtract (hf : IsWeak f g) (hg : MemLp g 2 normal)
    (hi : ∀ a b, IntervalIntegrable f volume a b) :
    IsWeak (f - Sobolev.primitive g) (fun _ => 0) := by
  intro a b hab p hp hl hr
  have hd := (hp.continuous_deriv (by simp)).continuousOn (s := uIcc a b)
  have hF := of_absolute (Sobolev.absolute hg) (Sobolev.derivative hg)
  simp only [Pi.sub_apply,sub_mul,zero_mul,intervalIntegral.integral_zero,neg_zero]
  rw [intervalIntegral.integral_sub ((hi _ _).mul_continuousOn hd)
    (((Sobolev.continuous hg).intervalIntegrable _ _).mul_continuousOn hd),
    hf a b hab p hp hl hr,hF a b hab p hp hl hr,sub_self]

def average (F : ℝ → ℝ) (a b l r : ℝ) :=
  ∫ x in a..b, F x * deriv (step l r) x

theorem same (hF : IsWeak F (fun _ => 0)) (hi : IntervalIntegrable F volume a b)
    (hl : a ≤ l) (hlr : l < r) (hr : r ≤ b) (hu : a ≤ u) (huv : u < v) (hv : v ≤ b) :
    average F a b l r = average F a b u v := by
  have he := hF a b (hl.trans_lt (hlr.trans_le hr)) _ ((smooth l r).sub (smooth u v))
    (fun x hx => by simp only [low hlr (hx.trans hl),low huv (hx.trans hu),sub_self])
    (fun x hx => by simp only [high hlr (hr.trans hx),high huv (hv.trans hx),sub_self])
  simp only [deriv_fun_sub (diff l r _) (diff u v _),mul_sub,zero_mul,sub_self,intervalIntegral.integral_zero,
    neg_zero] at he
  rw [intervalIntegral.integral_sub (hi.mul_continuousOn (deriv_cont _ _).continuousOn)
    (hi.mul_continuousOn (deriv_cont _ _).continuousOn)] at he
  exact sub_eq_zero.mp he

end RegularCapacity.WeakDerivative
end
