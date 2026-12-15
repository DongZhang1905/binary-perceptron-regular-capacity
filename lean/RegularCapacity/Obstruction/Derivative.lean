import RegularCapacity.Obstruction.Averaging
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The operator bound on the heat Jacobian
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Obstruction

open Matrix MeasureTheory Filter Topology
open Spectral

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {m n L : ℝ} {A B : Matrix ι κ ℝ} {x y : κ → ℝ}
def unflatten (h : ι × κ → ℝ) : Matrix ι κ ℝ := Matrix.of fun i j => h (i,j)

theorem unflatten_norm (h : ι × κ → ℝ) : normF (unflatten h) = length h := by
  rw [normF,length,frobSq,energy,Fintype.sum_prod_type_right]
  rfl

def JacobianAt (f : Matrix ι κ ℝ → κ → ℝ) (X : Matrix ι κ ℝ)
    (V : Matrix κ (ι × κ) ℝ) :=
  ∀ h j, HasDerivAt (fun t : ℝ => f (X + t • unflatten h) j) ((V *ᵥ h) j) 0

theorem derivative_length {f : Matrix ι κ ℝ → κ → ℝ}
    (hl : ∀ X Y, gap (f X) (f Y) ≤ L*normF (X-Y))
    {X : Matrix ι κ ℝ} {V : Matrix κ (ι × κ) ℝ} (hd : JacobianAt f X V)
    (h : ι × κ → ℝ) : length (V *ᵥ h) ≤ L*length h := by
  let q (t : ℝ) := t⁻¹ • (f (X+t • unflatten h) - f X)
  have hh (j) : Tendsto (fun t => q t j) (𝓝[>] 0) (𝓝 ((V *ᵥ h) j)) := by
    simpa only [q,Pi.smul_apply,Pi.sub_apply,zero_add,zero_smul,add_zero]
      using (hd h j).tendsto_slope_zero_right
  have hv : Tendsto (fun t => length (q t)) (𝓝[>] 0) (𝓝 (length (V *ᵥ h))) :=
    (tendsto_finsetSum Finset.univ (fun j _ => (hh j).pow 2)).sqrt
  apply le_of_tendsto hv
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  have he := hl (X + t • unflatten h) X
  rw [add_sub_cancel_left,normF_smul,unflatten_norm,abs_of_pos ht] at he
  unfold q length
  rw [energy_smul,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,abs_of_pos (by positivity)]
  apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ t⁻¹)).trans
  exact le_of_eq (by field_simp; rfl)

theorem transpose_energy {I J : Type*} [Fintype I] [Fintype J] {V : Matrix I J ℝ}
    (hl : 0 ≤ L) (h : ∀ x, length (V *ᵥ x) ≤ L*length x) : Bound Vᵀ (L^2) := by
  intro y
  have he : length (Vᵀ *ᵥ y) ≤ L*length y := by
    apply length_of_dot (mul_nonneg hl (length_nonneg _))
    intro x
    rw [mulVec_transpose,← dotProduct_mulVec]
    exact (dot_bound _ _).trans ((mul_le_mul_of_nonneg_left (h x) (length_nonneg _)).trans
      (le_of_eq (by ring)))
  simpa only [mul_pow,length_sq] using pow_le_pow_left₀ (length_nonneg _) he 2

theorem jacobian_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hn : 0 < n) (hl : 0 ≤ L)
    {D : Ω → Matrix ι κ ℝ} (hd : Measurable D) {F : Matrix ι κ ℝ → κ → ℝ}
    (hF : LipschitzOutput n L F) {X : Matrix ι κ ℝ} {V : Matrix κ (ι × κ) ℝ}
    (hj : JacobianAt (average μ D n F) X V) : Bound Vᵀ (L^2) :=
  transpose_energy hl (derivative_length (average_lipschitz hn hl hd hF) hj)

end RegularCapacity.Obstruction
end
