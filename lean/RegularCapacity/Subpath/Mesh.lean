import RegularCapacity.Weave.Marginal
import RegularCapacity.Mesh.Optimal
import RegularCapacity.Variance.Speed

/-!
# Finite tests of the variance budget along a marginal curve
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Subpath

open MeasureTheory Filter Topology Set
open ProbabilityTheory Columns Retiming
open Sampling (Uniform)
open Panel (edge)
open ScalarClock (timeMeasure)
variable {L : ℝ → Law} {m : ℝ → ℝ} {P Q : Path} {s t c δ : ℝ} {n k i j : ℕ}

def score (m : ℝ → ℝ) (s t : ℝ) : ℝ := (∫ r in Ioc s t, m r) / √(t-s)

structure Curve (L : ℝ → Law) (m : ℝ → ℝ) : Prop where
  int : Integrable m timeMeasure
  moment : ∀ t ∈ Icc (0:ℝ) 1, (L t).moment = t
  transition : ∀ s t, 0 ≤ s → s < t → t ≤ 1 → Mesh.Edge (L s) (L t) |score m s t|

theorem times (hd : Uniform δ n) : Mesh.Times n (edge δ) := by
  refine ⟨?_,Panel.initial,Panel.finish hd,fun _ _ hij _ => Panel.ordered hd.1.le hij⟩
  by_contra! h
  have hh := hd.2
  rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,zero_mul] at hh
  exact zero_ne_one hh

def blocks (δ : ℝ) (m : ℝ → ℝ) (i : ℕ) := |score m (edge δ i) (edge δ (i+1))|

theorem Curve.chain (h : Curve L m) (hd : Uniform δ n) :
    Mesh.Chain n (edge δ) (blocks δ m) (L ∘ edge δ) := by
  refine ⟨times hd,fun _ hi => h.moment _ (hd.range hi),fun i hi => ?_⟩
  exact h.transition _ _ (hd.range hi.le).1 (sub_pos.mp (by rw [Panel.length hd];exact hd.1))
    (hd.range hi).2

def bill (m : ℝ → ℝ) (s t c : ℝ) : ℝ := 2*c*(∫ r in Ioc s t, m r) - c^2*(t-s)

theorem cell (hst : s < t) (m : ℝ → ℝ) (c : ℝ) :
    bill m s t c ≤ |score m s t| ^ 2 := by
  rw [bill,sq_abs,score,div_pow,Real.sq_sqrt (sub_nonneg.mpr hst.le),
    le_div_iff₀ (sub_pos.mpr hst)]
  nlinarith only [sq_nonneg ((∫ r in Ioc s t, m r) - c*(t-s))]

end RegularCapacity.Subpath
end

/-!
# Summing the tangent estimates and differentiating the limiting inequality
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Subpath

open MeasureTheory Filter Topology Set
open ProbabilityTheory Columns Retiming
open Sampling (Uniform)
open Panel (edge)
open ScalarClock (timeMeasure)
variable {L : ℝ → Law} {m : ℝ → ℝ} {P Q : Path} {s t c δ : ℝ} {n k i j : ℕ}
open Slack (tail tail_drop tail_continuous tail_deriv_ae)
variable {x y : ℝ} {F : ℕ → Path} {d : ℕ → ℝ} {N : ℕ → ℕ}

theorem interval (hi : Integrable m timeMeasure) : IntervalIntegrable m volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hi

def slope (m : ℝ → ℝ) (c s : ℝ) : ℝ := 2*c*tail m s + c^2*s

theorem slope_diff (hi : Integrable m timeMeasure) (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ 1) (c : ℝ) :
    slope m c s - slope m c t = bill m s t c := by
  rw [slope,slope,bill,← intervalIntegral.integral_of_le hst,← tail_drop (interval hi) hs hst ht]
  ring

def net (m : ℝ → ℝ) (P : Path) (c s : ℝ) := slope m c s - tail (fun r => P.h r ^ 2) s

theorem net_diff (hi : Integrable m timeMeasure) (P : Path) (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ 1) (c : ℝ) :
    net m P c s - net m P c t = bill m s t c - spent P s t := by
  rw [net,net,← slope_diff hi hs hst ht,spent,← intervalIntegral.integral_of_le hst,
    ← tail_drop (interval (P.finite_cost timeMeasure)) hs hst ht]
  ring

theorem sum (hd : Uniform δ n) (hi : Integrable m timeMeasure)
    (hh : ∀ l < n, blocks δ m l ^ 2 ≤ spent P (edge δ l) (edge δ (l+1)))
    (hij : i ≤ j) (hj : j ≤ n) (c : ℝ) :
    bill m (edge δ i) (edge δ j) c ≤ spent P (edge δ i) (edge δ j) := by
  rw [← sub_nonpos,← net_diff (s := edge δ i) (t := edge δ j) hi P (hd.range (hij.trans hj)).1 (Panel.ordered hd.1.le hij)
    (hd.range hj).2,sub_nonpos]
  induction j,hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    have hj' := Nat.le_of_succ_le hj
    refine (ih hj').trans ?_
    have hs : edge δ j < edge δ (j+1) := sub_pos.mp (by rw [Panel.length hd];exact hd.1)
    rw [← sub_nonpos,net_diff (s := edge δ j) (t := edge δ (j+1)) hi P (hd.range hj').1 hs.le (hd.range hj).2,sub_nonpos]
    exact (cell hs m c).trans (hh j hj)

theorem recover (hi : Integrable m timeMeasure)
    (hb : ∀ s t, s ∈ Ioo (0:ℝ) 1 → t ∈ Ioo (0:ℝ) 1 → s < t →
      ∀ c, bill m s t c ≤ spent P s t) :
    ∀ᵐ t ∂timeMeasure, m t ^ 2 ≤ P.h t ^ 2 := by
  have hn (c : ℝ) : MonotoneOn (net m P c) (Ioo 0 1) := by
    intro s hs t ht hst
    rcases hst.eq_or_lt with rfl|hlt
    · exact le_rfl
    rw [← sub_nonpos,net_diff hi P hs.1.le hlt.le ht.2.le,sub_nonpos]
    exact hb s t hs ht hlt c
  filter_upwards [ScalarClock.inside,ae_restrict_of_ae (tail_deriv_ae (interval hi)),
    ae_restrict_of_ae (tail_deriv_ae (interval (P.finite_cost timeMeasure)))] with t ht hm hp
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2.le⟩
  have hd : HasDerivAt (net m P (m t)) (P.h t ^ 2 - m t ^ 2) t := by
    have hx := (((hm ht').const_mul (2*m t)).add
      ((hasDerivAt_id' t).const_mul (m t ^ 2))).sub (hp ht')
    rw [show P.h t ^ 2 - m t ^ 2 = 2 * m t * -m t + m t ^ 2 * 1 - -P.h t ^ 2 by ring]
    exact hx
  have hr := (hn (m t)).derivWithin_nonneg (x := t)
  rw [derivWithin_of_mem_nhds (Ioo_mem_nhds ht.1 ht.2),hd.deriv] at hr
  exact sub_nonneg.mp hr

end RegularCapacity.Subpath
end
