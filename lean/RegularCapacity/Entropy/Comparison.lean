import RegularCapacity.Entropy.Identity

/-!
# The affinity inequality with a regularized remaining-time denominator
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Entropy

open MeasureTheory Filter Topology Set
open Columns Projection
variable {a r t x : ℝ} {P : Columns.Path}

open Endpoint

def test (a x : ℝ) := a^2 - min (x^2) 1
def lag (a t : ℝ) := (a^2 - min t 1)⁻¹

theorem admissible (ha : 1 < a) : ColumnAdmissible (test a) := by
  have hc : Continuous (test a) :=
    continuous_const.sub ((continuous_id.pow 2).min continuous_const)
  refine ⟨hc,a^2-1,sub_pos.2 (span ha),a^2,fun x => ?_⟩
  exact ⟨sub_le_sub_left (min_le_right _ _) _,sub_le_self _ (le_min (sq_nonneg _) zero_le_one)⟩

theorem exact_mean (M : Law) (a : ℝ) : M.eval (test a) = a^2-M.moment := by
  calc
    _ = ∫ x, a^2-x^2 ∂M.μ := integral_congr_ae
      (M.sq_bound.mono fun x hx => by rw [test,min_eq_left hx])
    _ = _ := by
      rw [integral_sub (integrable_const _) M.sq_integrable]
      exact congrArg (fun s => s-M.moment) (M.const _)

theorem cost_control (hp : Full P) (ha : 1 < a) (ht : t ∈ Icc (0:ℝ) 1) :
    P.h t^2 * lag a t ≤ (P.rate t).eval (weight a) := by
  have he := trial_bound (P.state t).μ (P.rate t).μ (admissible ha)
  change P.h t^2 ≤ (P.state t).eval (test a) * (P.rate t).eval (weight a) at he
  rw [exact_mean,hp.moment ht] at he
  rw [lag,min_eq_left ht.2,← div_eq_mul_inv,div_le_iff₀' (sub_pos.2 (ht.2.trans_lt (span ha)))]
  exact he

theorem lag_positive (ha : 1 < a) (t : ℝ) : 0 < lag a t :=
  inv_pos.2 (sub_pos.2 ((min_le_right _ _).trans_lt (span ha)))

theorem lag_continuous (ha : 1 < a) : Continuous (lag a) :=
  (continuous_const.sub (continuous_id.min continuous_const)).inv₀ fun t =>
    (sub_pos.2 ((min_le_right t _).trans_lt (span ha))).ne'

end RegularCapacity.Entropy
end
