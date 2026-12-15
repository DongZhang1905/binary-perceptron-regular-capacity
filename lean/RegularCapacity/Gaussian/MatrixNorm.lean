import RegularCapacity.Gaussian.Centering
import RegularCapacity.Spectral.Frobenius

/-!
# Matching the two SLT norms to the squared energy multiplier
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

theorem norm_sq [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖^2 = energy x.ofLp := by
  simp only [EuclideanSpace.norm_sq_eq,energy,Real.norm_eq_abs,sq_abs]

theorem op_le (hk : 0 ≤ K) (hf : Bound F K) : operatorNorm F ≤ √K := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg K)
  intro x
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt hk,norm_sq,norm_sq]
  exact hf x.ofLp

theorem op_pos (h : F ≠ 0) : 0 < operatorNorm F := by
  refine norm_pos_iff.mpr ?_
  intro he
  exact h (Matrix.toEuclideanCLM.injective (he.trans (map_zero _).symm))

theorem frob_eq (F : Matrix (Fin d) (Fin d) ℝ) :
    frobeniusNorm F^2 = frobSq F := by
  rw [frobeniusNorm_sq,← frobSq_transpose]
  rfl

theorem frob_le (hf : Bound F K) : frobeniusNorm F^2 ≤ d*K := by
  rw [frob_eq]
  simpa using hf.frob

theorem frob_pos (h : F ≠ 0) : 0 < frobeniusNorm F := by
  obtain ⟨i,j,hij⟩ : ∃ i j, F i j ≠ 0 := by
    by_contra! hz
    exact h (Matrix.ext fun i j => hz i j)
  refine Real.sqrt_pos.2 (Finset.sum_pos' (fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _)
    ⟨i,Finset.mem_univ i,?_⟩)
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨j,Finset.mem_univ j,sq_pos_of_ne_zero hij⟩

end RegularCapacity.Gaussian
end
