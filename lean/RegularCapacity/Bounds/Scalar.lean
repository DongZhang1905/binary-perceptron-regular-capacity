import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Bounds

/-- Trial loads in Theorem 1. -/
def lower : ℝ := 7624006147 / 10^10
def upper : ℝ := 7624262932 / 10^10

theorem trial_loads : 0 < lower ∧ lower < upper ∧ upper < 1 := by
  norm_num [lower, upper]

theorem width : upper - lower = 256785 / (10:ℝ)^10 := by
  norm_num [upper, lower]

/-- Appendix C. D here is the normalized derivative cost D_S. -/
def initialization (a c E J D : ℝ) : Prop :=
  a * E < c^2 ∧ J * D < E

theorem initial_from_ratios {c E J D : ℝ}
    (hE : 0 < E) (h₁ : 0.76240061478 < c^2 / E)
    (h₂ : J * D / E < 0.99999899991) : initialization lower c E J D := by
  constructor
  · exact (lt_div_iff₀ hE).mp (lt_trans (by norm_num [lower]) h₁)
  · simpa only [one_mul] using (div_lt_iff₀ hE).mp
      (show J * D / E < 1 from h₂.trans (by norm_num))

/-- The strict initialization reserve permits an explicit interval of loads. -/
theorem initial_reserve {c E J D : ℝ}
    (hE : 0 < E) (h₁ : 0.76240061478 < c^2 / E)
    (h₂ : J * D / E < 0.99999899991) :
    ∀ a, a ≤ lower + 8 / 10^11 → initialization a c E J D := by
  intro a ha
  refine ⟨(lt_div_iff₀ hE).mp (lt_of_le_of_lt ?_ h₁), (initial_from_ratios hE h₁ h₂).2⟩
  exact ha.trans (by norm_num [lower])

/-- The centered potential (D.3) with w denoting the mean initial curvature. -/
def potential (a D w V : ℝ) := V - a * (D + w) / 2

theorem potential_of_limits {a ρ D w V : ℝ}
    (h : Real.sqrt (a*ρ)*D ≤ V + (a*D - a*w)/2) :
    (Real.sqrt (a*ρ) - a)*D ≤ potential a D w V := by
  unfold potential
  linarith

theorem exclude_of_negative {a ρ D w V : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ D)
    (test : (Real.sqrt (a*ρ) - a)*D ≤ potential a D w V)
    (neg : potential a D w V < 0) : ρ < a := by
  by_contra! h
  have hs : a ≤ Real.sqrt (a*ρ) := by
    calc
      a = Real.sqrt (a*a) := (Real.sqrt_mul_self ha).symm
      _ ≤ Real.sqrt (a*ρ) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h ha)
  exact (not_lt_of_ge (mul_nonneg (sub_nonneg.mpr hs) hd)) (test.trans_lt neg)

/-- A check using only the outward-rounded numbers printed in Appendix D. -/
theorem rounded_potential {D w V : ℝ}
    (hD : 1.06371340850029 ≤ D) (hw : 0.62554047159328 ≤ w)
    (hV : V ≤ 0.64396578698118) :
    potential upper D w V < -(5.55 / 10^11) := by
  unfold potential upper
  linarith

theorem from_rounded_values {ρ D w V : ℝ}
    (test : (Real.sqrt (upper * ρ) - upper)*D ≤ potential upper D w V)
    (hD : 1.06371340850029 ≤ D) (hw : 0.62554047159328 ≤ w)
    (hV : V ≤ 0.64396578698118) : ρ < upper :=
  exclude_of_negative (trial_loads.1.trans trial_loads.2.1).le
    (le_trans (by norm_num) hD) test ((rounded_potential hD hw hV).trans (by norm_num))

theorem normalize_potential {a D w V k : ℝ} :
    potential a (k*D) (k*w) (k*V) = k * potential a D w V := by
  unfold potential
  ring

end RegularCapacity.Bounds
