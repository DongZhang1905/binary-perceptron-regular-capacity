import RegularCapacity.GaussianDual.Affinity

/-!
# Combining a frozen spatial test with the time estimate on one interval
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianDual

open MeasureTheory Filter Topology Set
open Heat (conv k kx kxx)
open scoped Real
variable {t x y z r a b d : ℝ}
open Columns Retiming
variable {P : Columns.Path} {D : Datum} {v : ℝ → ℝ} {ε : ℝ}
variable {l u m : ℝ}

theorem lower_rate (hv : Density v a b) (hm : Matches P v a b)
    (hl : a ≤ l) (h : l ≤ u) (hu : u ≤ b) (ht : 0 < t)
    (hw : ∀ x ∈ Ioc l u, (P.state x).eval (D.weight t) ≤ m) :
    (2*mass P a b-m)*(cum a b v u-cum a b v l) ≤
      (∫ x in Ioc l u, (P.rate x).eval (D.test ht).dd) := by
  rw [hv.diff hl h hu,← integral_const_mul]
  refine integral_mono_ae ((hv.part hl hu).const_mul _) (P.rate_integrable (D.test ht).continuous _ _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc hl hu) hm] with x hx he
  have h₁ := local_am P D ht x (hv.nonneg _) he
  linarith only [h₁,mul_le_mul_of_nonneg_left (hw x hx) (hv.nonneg x)]

theorem interval (hp : Full P) (hv : Density v a b) (hm : Matches P v a b)
    (ha : 0 ≤ a) (hb : b ≤ 1) (hl : a ≤ l) (h : l ≤ u) (hu : u ≤ b)
    (ht : 0 < t) (hε : 0 < ε)
    (hw : ∀ x ∈ Ioc l u, (P.state x).eval (D.weight t) ≤ (P.state u).eval (D.weight t)+2*ε)
    (hr : t-r = cum a b v u-cum a b v l)
    (he : (t-r)/2*((P.state u).eval (D.weight t)-ε) ≤
      (P.state u).eval (D.value r)-(P.state u).eval (D.value t)) :
    (mass P a b-2*ε)*(t-r) ≤ (P.state u).eval (D.value r)-(P.state l).eval (D.value t) := by
  have h₁ := lower_rate hv hm hl h hu ht hw
  have h₂ := subinterval hp (ha.trans hl) (hu.trans hb) (D.test ht) u (right_mem_Icc.mpr h)
  rw [← hr] at h₁
  have h₃ : 0 ≤ t-r := hr.symm ▸ sub_nonneg.mpr (hv.mono h)
  change (P.state u).eval (D.value t)-(P.state l).eval (D.value t) = _ at h₂
  linarith only [h₁,h₂,he,mul_nonneg hε.le h₃]

end RegularCapacity.GaussianDual
end
