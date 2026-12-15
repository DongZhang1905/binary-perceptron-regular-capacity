import RegularCapacity.Endpoint.DriftDual

/-!
# Duality for the localized endpoint inequality

Here P is the speed of the physical clock, p its level and T the
speed of the column clock. The row reference measure dominates the
two variance measures. Their densities are r and s. The column
reference measure dominates the two laws with densities m and k.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Endpoint

open Spectral

open MeasureTheory

theorem row_bound {r s d : ℝ → ℝ} (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hr : Density r) (hs : Density s) (hd : RowAdmissible d) :
    rowValue μ r s d ≤ ∫ x, loss (r x) (s x) ∂μ := by
  obtain ⟨C,hC⟩ := hd.2.1.exists_bound_of_continuous hd.1
  have hb : ∀ x, d x ∈ Set.Icc 0 C := fun x =>
    ⟨hd.2.2 x,(le_abs_self _).trans (by simpa using hC x)⟩
  exact integral_mono (row_integrable μ hr hs hd.1.measurable hb)
    (loss_integrable μ hr hs) (fun x => variance_dual (hr.bounds x).1 (hs.bounds x).1
      (hd.2.2 x))

theorem drift_bound {g l : ℝ → ℝ} {P : ℝ} {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hp : 0 ≤ P) (h₀ : P = 0 → g =ᵐ[ν] 0) (hg : MemLp g 2 ν)
    (hl : Continuous l) (hk : HasCompactSupport l) :
    driftValue ν P g l ≤ (∫ x, (g x)^2 ∂ν)/P := by
  rcases hp.eq_or_lt with h|h
  · subst P
    rw [div_zero,driftValue]
    apply le_of_eq
    apply integral_eq_zero_of_ae
    filter_upwards [h₀ rfl] with x hx
    simp [hx]
  rw [drift_gap h hg (hl.memLp_of_hasCompactSupport hk)]
  exact sub_le_self _ (mul_nonneg h.le (integral_nonneg (fun _ => sq_nonneg _)))

structure Rates where
  ν : Measure ℝ
  row : Measure ℝ
  col : Measure ℝ
  finiteν : IsFiniteMeasure ν
  finiteRow : IsFiniteMeasure row
  finiteCol : IsFiniteMeasure col
  g : ℝ → ℝ
  r : ℝ → ℝ
  s : ℝ → ℝ
  m : ℝ → ℝ
  k : ℝ → ℝ
  a : ℝ
  p : ℝ
  P : ℝ
  T : ℝ
  load : 0 ≤ a
  clock : 0 < p
  speed : 0 ≤ P
  time : 0 ≤ T
  drift : MemLp g 2 ν
  flat : P = 0 → g =ᵐ[ν] 0
  reference : Density r
  variance : Density s
  law : Density m
  rate : Density k

namespace Rates

attribute [instance] finiteν finiteRow finiteCol

variable (R : Rates)

def cost : ℝ :=
  (∫ x, (R.g x)^2 ∂R.ν)/R.P + (∫ x, loss (R.r x) (R.s x) ∂R.row)/R.p

def budget : ℝ := R.T*(affinity R.col R.m R.k)^2

def deviation (l d z : ℝ → ℝ) : ℝ :=
  R.a*(driftValue R.ν R.P R.g l+rowValue R.row R.r R.s d/R.p) -
    R.T*columnValue R.col R.m R.k z

def Tests : Prop :=
  ∀ l d z, Continuous l → HasCompactSupport l → RowAdmissible d →
    ColumnAdmissible z → R.deviation l d z ≤ 0

theorem optimize (h : R.Tests) : R.a*R.cost ≤ R.budget := by
  apply column_optimize R.law R.rate (F := fun z => R.T*z) (by fun_prop)
    (fun _ _ hz => mul_le_mul_of_nonneg_left hz R.time)
  intro z hz
  apply row_optimize (μ := R.row)
    (F := fun v => R.a*((∫ x, R.g x^2 ∂R.ν)/R.P+v/R.p))
    R.reference R.variance (by fun_prop)
    (fun _ _ hv => mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (div_le_div_of_nonneg_right hv R.clock.le)) R.load)
  intro d hd
  apply drift_optimize (F := fun b => R.a*(b+rowValue R.row R.r R.s d/R.p))
    R.speed R.drift (by fun_prop)
  exact fun l hl hk => sub_nonpos.mp (h l d z hl hk hd hz)

theorem tests_iff : R.Tests ↔ R.a*R.cost ≤ R.budget := by
  refine ⟨R.optimize,?_⟩
  intro h l d z hl hk hd hz
  apply sub_nonpos.mpr
  refine le_trans ?_ (h.trans (mul_le_mul_of_nonneg_left
    (affinity_le R.col R.law R.rate hz) R.time))
  exact mul_le_mul_of_nonneg_left (add_le_add
    (drift_bound R.speed R.flat R.drift hl hk)
    (div_le_div_of_nonneg_right (row_bound R.row R.reference R.variance hd) R.clock.le))
      R.load

end Rates

end RegularCapacity.Endpoint
end
