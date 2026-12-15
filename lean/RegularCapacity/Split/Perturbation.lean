import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Split

/-- Under the time change, the first coordinate is the residual energy
and the second its second moment. The affinity lies in [√R,1]. -/
theorem affinity_bounds {R D : ℝ} (hR : 0 < R) (hlo : R^2 ≤ D) (hhi : D ≤ R) :
    √R ≤ R / √D ∧ R / √D ≤ 1 := by
  have hp := Real.sqrt_pos.mpr ((sq_pos_of_pos hR).trans_le hlo)
  constructor
  · rw [le_div_iff₀ hp]
    exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hhi)
      (Real.sqrt_nonneg R)).trans_eq (Real.mul_self_sqrt hR.le)
  · rw [div_le_iff₀ hp, one_mul]
    exact (Real.sqrt_sq hR.le).symm.trans_le (Real.sqrt_le_sqrt hlo)

/-- The row mixture has twice the perturbation mass of the column mixture.
The constants are uniform all the way to the right endpoint. -/
theorem mixed_budget {θ h r : ℝ} (hθ : 0 ≤ θ) (hhalf : θ ≤ 1/2)
    (hh : 0 ≤ h) (hr : 0 ≤ r) :
    √(1 + θ/2) * ((1 - 2*θ)*h + θ/2*r) ≤ (1-θ)*h + θ*r := by
  have hs : √(1 + θ/2) ≤ 1 + θ/2 :=
    (Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩)
  have hp : 0 ≤ 1 - 2 * θ := by linarith
  have hc : (1 + θ/2) * (1 - 2*θ) ≤ 1-θ := by nlinarith
  have hd : (1 + θ/2) * (θ/2) ≤ θ := by nlinarith
  calc
    _ ≤ (1 + θ/2) * ((1 - 2*θ)*h + θ/2*r) :=
      mul_le_mul_of_nonneg_right hs (by positivity)
    _ = (1 + θ/2) * (1 - 2*θ) * h + (1 + θ/2) * (θ/2) * r := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hc hh)
      (mul_le_mul_of_nonneg_right hd hr)

theorem perturb_load {a θ h r s u : ℝ} (ha : 0 < a)
    (hθ : 0 < θ) (hhalf : θ ≤ 1/2) (hh : 0 ≤ h) (hr : 0 ≤ r)
    (row : √a * s ≤ (1 - 2*θ)*h + 2*θ*(r/4))
    (column : (1-θ)*h + θ*r ≤ u) :
    a < a * (1 + θ / 2) ∧ √(a*(1 + θ/2)) * s ≤ u := by
  refine ⟨by nlinarith, ?_⟩
  rw [Real.sqrt_mul ha.le, mul_comm (Real.sqrt a), mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left row (Real.sqrt_nonneg _))
  rw [show 2*θ*(r/4) = θ/2*r by ring]
  exact (mixed_budget hθ.le hhalf hh hr).trans column

/-- If a pointwise deficit is repaired by truncating both controls with
one common factor, its squared cost is the squared scalar shortfall. -/
def truncation (h g : ℝ) : ℝ := if h = 0 then 1 else min 1 (g/h)

theorem truncation_bounds {h g : ℝ} (hh : 0 ≤ h) (hg : 0 ≤ g) :
    0 ≤ truncation h g ∧ truncation h g ≤ 1 ∧
    truncation h g * h = min h g ∧
    (1 - truncation h g)*h = max (h-g) 0 := by
  rcases hh.eq_or_lt with he|hp
  · subst h
    simp [truncation, min_eq_left hg, max_eq_right (neg_nonpos.mpr hg)]
  have ht : truncation h g = min 1 (g/h) := by simp [truncation, hp.ne']
  have hf : truncation h g * h = min h g := by
    rw [ht, min_mul_of_nonneg _ _ hh, one_mul, div_mul_cancel₀ _ hp.ne']
  refine ⟨by rw [ht]; exact le_min zero_le_one (div_nonneg hg hh),
    by rw [ht]; exact min_le_left _ _, hf, ?_⟩
  rw [sub_mul, one_mul, hf]
  rcases le_total h g with he|he
  · rw [min_eq_left he, max_eq_right (sub_nonpos.mpr he), sub_self]
  · rw [min_eq_right he, max_eq_left (sub_nonneg.mpr he)]

theorem truncation_cost {a h g b n : ℝ} (hh : 0 ≤ h)
    (hg : 0 ≤ g) (budget : a*(b^2+n^2) ≤ h^2) :
    let t := truncation h g
    a*((t*b)^2 + (t*n)^2) ≤ g^2 ∧
    a*((b-t*b)^2 + (n-t*n)^2) ≤ (max (h-g) 0)^2 := by
  obtain ⟨_,_,ht',ht''⟩ := truncation_bounds hh hg
  dsimp only
  constructor
  · calc
      _ = (truncation h g)^2*(a*(b^2+n^2)) := by ring
      _ ≤ (truncation h g)^2*h^2 := mul_le_mul_of_nonneg_left budget (sq_nonneg _)
      _ = (min h g)^2 := by rw [← mul_pow, ht']
      _ ≤ g^2 := pow_le_pow_left₀ (le_min hh hg) (min_le_right _ _) _
  · calc
      _ = (1-truncation h g)^2*(a*(b^2+n^2)) := by ring
      _ ≤ (1-truncation h g)^2*h^2 := mul_le_mul_of_nonneg_left budget (sq_nonneg _)
      _ = _ := by rw [← mul_pow, ht'']

end RegularCapacity.Split
