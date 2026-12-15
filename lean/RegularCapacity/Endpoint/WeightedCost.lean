import RegularCapacity.Endpoint.Rates
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Contraction of the positive-part variance cost under integration

An explicit bounded test at the two integrated masses reduces the
inequality to the pointwise square dual. This argument includes
singular measures and zero masses.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Endpoint

open Spectral

open MeasureTheory Filter Topology

theorem recover_loss {u v c : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : ∀ d : ℝ, 0 ≤ d → weight d*u-d*v ≤ c) :
    loss u v ≤ c := by
  have ht : Tendsto (fun n => (1-accuracy n)*loss u v) atTop (𝓝 (loss u v)) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub accuracy_zero).mul_const (loss u v)
  apply le_of_tendsto ht
  apply Eventually.of_forall
  intro n
  have he : 1-accuracy n ∈ Set.Ico (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr ((div_le_one (by positivity : 0 < (n:ℝ)+1)).mpr (by simp)),
      sub_lt_self _ (accuracy_pos n)⟩
  exact (rowTest_gain hu hv he).trans (h _ (rowTest_bounds hu he).1)

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
variable {w m r g k : X → ℝ}

theorem weighted_loss (hw : ∀ x, 0 ≤ w x)
    (hr : ∀ x, 0 ≤ r x) (hk : ∀ x, 0 ≤ k x)
    (hu : Integrable (fun x => w x*r x) μ) (hv : Integrable (fun x => w x*k x) μ)
    (hc : Integrable (fun x => w x*loss (r x) (k x)) μ) :
    loss (∫ x, w x*r x ∂μ) (∫ x, w x*k x ∂μ) ≤ ∫ x, w x*loss (r x) (k x) ∂μ := by
  apply recover_loss (integral_nonneg (fun x => mul_nonneg (hw x) (hr x)))
    (integral_nonneg (fun x => mul_nonneg (hw x) (hk x)))
  intro d hd
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_sub (hu.const_mul _) (hv.const_mul _)]
  apply integral_mono ((hu.const_mul _).sub (hv.const_mul _)) hc
  intro x
  simp only [Pi.sub_apply]
  linarith only [mul_le_mul_of_nonneg_left (variance_dual (hr x) (hk x) hd) (hw x)]

theorem weighted_drift (hw : ∀ x, 0 ≤ w x) (hm : ∀ x, 0 ≤ m x)
    (hu : Integrable (fun x => w x*m x) μ)
    (hv : Integrable (fun x => w x*(g x*m x)) μ)
    (hc : Integrable (fun x => w x*(g x^2*m x)) μ) :
    (∫ x, w x*(g x*m x) ∂μ)^2 / (∫ x, w x*m x ∂μ) ≤
      ∫ x, w x*(g x^2*m x) ∂μ := by
  have hn : 0 ≤ ∫ x, w x*m x ∂μ := integral_nonneg fun x => mul_nonneg (hw x) (hm x)
  rcases hn.eq_or_lt with hz|hp
  · rw [← hz,div_zero]
    exact integral_nonneg fun x => mul_nonneg (hw x) (mul_nonneg (sq_nonneg _) (hm x))
  rw [div_le_iff₀ hp]
  apply integral_cauchy hc hv hu
  exact Eventually.of_forall fun x => ⟨mul_nonneg (hw x) (mul_nonneg (sq_nonneg _) (hm x)),
    mul_nonneg (hw x) (hm x), le_of_eq (by ring)⟩

theorem loss_mul {q k n : ℝ} (hn : 0 ≤ n) :
    loss (n*q) (n*k) = n*loss q k := by
  rw [loss,loss,Real.sqrt_mul hn,Real.sqrt_mul hn,← mul_sub,
    ← mul_zero (√n),← mul_max_of_nonneg _ _ (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt hn,mul_zero]

theorem divided_loss {q n k : ℝ} (hn : 0 < n) :
    n*loss q (k/n) = loss (n*q) k := by
  rw [← loss_mul hn.le,mul_div_cancel₀ _ hn.ne']

theorem divided_cost {n k j q p P : ℝ} (hn : 0 < n) :
    n*((j/n)^2/P + loss q (k/n)/p) = (j^2/n)/P + loss (q*n) k/p := by
  rw [mul_add,← mul_div_assoc,← mul_div_assoc,divided_loss hn,mul_comm n q]
  congr 2
  field_simp

theorem cost_mono {n k j q p P d r : ℝ} (hn : 0 < n) (hp : 0 ≤ p) (hP : 0 ≤ P)
    (hd : j^2/n ≤ d) (hr : loss (q*n) k ≤ r) :
    n*((j/n)^2/P + loss q (k/n)/p) ≤ d/P + r/p := by
  rw [divided_cost hn]
  exact add_le_add (div_le_div_of_nonneg_right hd hP) (div_le_div_of_nonneg_right hr hp)

end RegularCapacity.Endpoint
end
