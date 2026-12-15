import RegularCapacity.Gaussian.Standard

/-!
# Matching the quadratic form and its trace centering in the SLT convention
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
open HansonWright
variable {X : Fin d → Ω → ℝ} {F : Matrix (Fin d) (Fin d) ℝ}

theorem form_eq (F : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    quadraticForm F x = x ⬝ᵥ F *ᵥ x := by
  simp only [quadraticForm,mulVec,dotProduct,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem expectation (h : Standard μ X) (F : Matrix (Fin d) (Fin d) ℝ) :
    (∫ ω, randomQuadraticForm F X ω ∂μ) = F.trace := by
  have hi (i j : Fin d) : Integrable (fun ω => F i j*X i ω*X j ω) μ := by
    simp only [mul_assoc]
    exact (h.integrable i j).const_mul _
  simp only [randomQuadraticForm,quadraticForm]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
  unfold Matrix.trace
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  simp only [mul_assoc,integral_const_mul,h.cross,mul_ite,mul_one,mul_zero]
  simp

theorem centered (h : Standard μ X) (F : Matrix (Fin d) (Fin d) ℝ) (ω : Ω) :
    centeredQuadraticForm μ F X ω =
      (fun i => X i ω) ⬝ᵥ F *ᵥ (fun i => X i ω)-F.trace := by
  rw [centeredQuadraticForm,expectation h,randomQuadraticForm,form_eq]

end RegularCapacity.Gaussian
end
