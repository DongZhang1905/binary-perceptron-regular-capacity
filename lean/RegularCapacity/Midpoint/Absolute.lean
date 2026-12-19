import RegularCapacity.Midpoint.Switch
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# The actual row budget at the optimum is absolutely continuous
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Midpoint

open MeasureTheory Filter Topology Set
open Columns Projection ProbabilityTheory Tightness RegularCapacity.Positive
open Bridge
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {B : NNReal → Ω → ℝ} {D : Lp ℝ 2 μ} {P : Columns.Path}
variable (H : IsPreBrownianReal B μ)

variable {x y : ℝ}

theorem slack_anti (hd : Optimum (natural H) (endpoint H) P D) :
    AntitoneOn (capacityAt P.h - row H D) (Icc (0:ℝ) 1) := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with he|he
  · rw [he]
  have hp := (costs H hd).profile
  rcases (hp.nonneg y hy).eq_or_lt with h|h
  · rw [← h]; exact hp.nonneg x hx
  exact (hp.strict_drop hx.1 he hy.2 h).le

theorem bound (hd : Optimum (natural H) (endpoint H) P D)
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (hxy : x ≤ y) :
    row H D x - row H D y ≤ y - x := by
  have h := slack_anti H hd hx hy hxy
  simp only [Pi.sub_apply] at h
  linarith only [h,Retiming.split_at P hxy hy.2,Retiming.spent_le P hxy]

theorem lipschitz (hd : Optimum (natural H) (endpoint H) P D) :
    LipschitzOnWith 1 (row H D) (Icc (0:ℝ) 1) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  simp only [Real.dist_eq,NNReal.coe_one,one_mul]
  rcases le_total x y with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Bridge.antitone H D h)),abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact bound H hd hx hy h
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Bridge.antitone H D h)),
    abs_of_nonneg (sub_nonneg.mpr h)]
  exact bound H hd hy hx h

theorem absolute (hd : Optimum (natural H) (endpoint H) P D) :
    AbsolutelyContinuousOnInterval (row H D) 0 1 := by
  have h := lipschitz H hd
  rw [← uIcc_of_le zero_le_one] at h
  exact h.absolutelyContinuousOnInterval

def rate (H : IsPreBrownianReal B μ) (D : Lp ℝ 2 μ) (x : ℝ) := -deriv (row H D) x

theorem rate_nonneg (D : Lp ℝ 2 μ) (x : ℝ) : 0 ≤ rate H D x :=
  neg_nonneg.mpr (Bridge.antitone H D).deriv_nonpos

theorem remaining (hd : Optimum (natural H) (endpoint H) P D) (hx : x ∈ Icc (0:ℝ) 1) :
    (∫ u in Ioc x 1, rate H D u) = row H D x := by
  have ha := (absolute H hd).mono (c := x) (d := 1) (by
    rw [uIcc_of_le hx.2,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc hx.1 le_rfl)
  have ht : row H D 1 = 0 := by
    rw [(costs H hd).terminal]
    simp [capacityAt]
  rw [← intervalIntegral.integral_of_le hx.2]
  unfold rate
  rw [intervalIntegral.integral_neg, ha.integral_deriv_eq_sub,ht,zero_sub,neg_neg]

end RegularCapacity.Midpoint
end
