import RegularCapacity.Columns.Symmetry

/-!
# The affinity does not decrease under symmetrization

For every positive test, both the original product and its reflected
product dominate the original squared affinity. The same holds after
averaging the two first factors and the two second factors.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Columns

open MeasureTheory Filter Topology Set
open Endpoint

theorem product_average {a b c d u : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hu : 0 ≤ u) (h : u ≤ a*b) (h' : u ≤ c*d) :
    u ≤ (a+c)/2*((b+d)/2) := by
  have hx : u*u ≤ (a*d)*(c*b) := calc
    _ ≤ (a*b)*(c*d) := mul_le_mul h h' hu (mul_nonneg ha hb)
    _ = _ := by ring
  have hy : 2*u ≤ a*d+c*b := by
    have hz : 0 ≤ a*d+c*b := by positivity
    nlinarith [sq_nonneg (a*d-c*b)]
  linarith

theorem symm_trial (M N : Law) {z : ℝ → ℝ} (hz : ColumnAdmissible z) :
    (overlap M.μ N.μ)^2 ≤ trial M.symm.μ N.symm.μ z := by
  obtain ⟨hf,c,hc,C,hb⟩ := hz
  have hp (x) := hc.trans_le (hb x).1
  have hi : Continuous (fun x => (z x)⁻¹) := hf.inv₀ fun x => (hp x).ne'
  have ht := trial_bound M.μ N.μ (z := z) ⟨hf,c,hc,C,hb⟩
  have hr := trial_bound M.μ N.μ (z := fun x => z (-x))
    ⟨hf.comp continuous_id.neg,c,hc,C,fun x => hb (-x)⟩
  change _ ≤ M.symm.eval z * N.symm.eval (fun x => (z x)⁻¹)
  rw [M.average hf,N.average hi]
  exact product_average (integral_nonneg fun x => (hp x).le)
    (integral_nonneg fun x => (inv_pos.mpr (hp x)).le)
    (integral_nonneg fun x => (hp (-x)).le)
    (integral_nonneg fun x => (inv_pos.mpr (hp (-x))).le)
    (sq_nonneg _) ht hr

theorem symm_bound (M N : Law) : overlap M.μ N.μ ≤ overlap M.symm.μ N.symm.μ := by
  have hu : overlap M.μ N.μ ^2 ≤ overlap M.symm.μ N.symm.μ ^2 := by
    apply (formula M.symm.μ N.symm.μ).2
    rintro _ ⟨z,hz,rfl⟩
    exact symm_trial M N hz
  nlinarith [overlap_nonneg M.symm.μ N.symm.μ]

theorem Path.increases (P : Path) (s : ℝ) : P.h s ≤ P.symm.h s :=
  symm_bound (P.state s) (P.rate s)
end RegularCapacity.Columns
end
