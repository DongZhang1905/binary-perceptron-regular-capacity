import RegularCapacity.Gaussian.Coordinates

/-!
# Exact Lipschitz scaling for the matrix reshape
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Gaussian

open MeasureTheory Filter Topology Set
open ProbabilityTheory Matrix Spectral
open Smoothing (normal)
open scoped Real
variable {ι κ Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {n K R ε : ℝ} {d : ℕ}
variable [Fintype ι] [Fintype κ] {A : Ω → Matrix ι κ ℝ}
variable {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ}
variable {g : Ξ → ι → ℝ} {h : Ξ → κ → ℝ} {M : ℝ} {z : ℝ → ℝ}

theorem distance (e : ι × κ ≃ Fin d) (hn : 0 < n) (x y : E d) :
    frobSq (matrixOf e n x-matrixOf e n y) = ‖x-y‖^2/n := by
  rw [norm_sq,energy,← e.sum_comp (fun k => ((x-y).ofLp k)^2),Fintype.sum_prod_type]
  simp only [frobSq,energy,transpose_apply,Matrix.sub_apply,matrixOf,Matrix.of_apply,
    ← sub_div,div_pow,Real.sq_sqrt hn.le,PiLp.sub_apply]
  rw [Finset.sum_comm]
  simp only [Finset.sum_div]

theorem lipschitz (e : ι × κ ≃ Fin d) (hn : 0 < n)
    {f : Matrix ι κ ℝ → ℝ} (hf : ∀ X Y, |f X-f Y| ≤ √(frobSq (X-Y))) :
    LipschitzWith ((√n)⁻¹).toNNReal (f ∘ matrixOf e n) := by
  apply lipschitzWith_iff_dist_le_mul.2
  intro x y
  rw [Real.dist_eq,dist_eq_norm,Real.coe_toNNReal _ (by positivity),← div_eq_inv_mul]
  have h := hf (matrixOf e n x) (matrixOf e n y)
  rw [distance e hn,Real.sqrt_div (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)] at h
  exact h

end RegularCapacity.Gaussian
end
