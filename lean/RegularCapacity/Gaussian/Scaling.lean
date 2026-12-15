import RegularCapacity.Gaussian.Quadratic

/-!
# Returning to arbitrary index types and the inverse square-root normalization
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
variable [Fintype ι] {F : Matrix ι ι ℝ} {g : Ω → ι → ℝ}

theorem change_index (e : κ ≃ ι) [Fintype κ] (hf : Bound F K) :
    Bound (F.submatrix e e) K := by
  have h₁ (x : ι → ℝ) : energy (x ∘ e) = energy x := e.sum_comp (fun i => x i^2)
  have h₂ (x : κ → ℝ) : energy (x ∘ e.symm) = energy x := e.symm.sum_comp (fun i => x i^2)
  intro x
  rw [submatrix_mulVec_equiv,h₁,← h₂ x]
  exact hf _

theorem change_form (e : κ ≃ ι) [Fintype κ] (F : Matrix ι ι ℝ) (x : ι → ℝ) :
    (x ∘ e) ⬝ᵥ F.submatrix e e *ᵥ (x ∘ e) - (F.submatrix e e).trace = x ⬝ᵥ F *ᵥ x - F.trace := by
  rw [submatrix_mulVec_equiv,Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id]
  exact congrArg₂ (· - ·) (e.sum_comp (fun i => x i*(F *ᵥ x) i)) (e.sum_comp (fun i => F i i))

theorem rescale (F : Matrix ι ι ℝ) (x : ι → ℝ) (hn : 0 < n) :
    (√n • x) ⬝ᵥ F *ᵥ (√n • x) - F.trace = n*(x ⬝ᵥ F *ᵥ x-F.trace/n) := by
  rw [mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    ← mul_assoc,← sq,Real.sq_sqrt hn.le,mul_sub,mul_div_cancel₀ _ hn.ne']

theorem quad [IsProbabilityMeasure μ] (hn : 0 < n) (hr : 0 < R)
    (hd : (Fintype.card ι:ℝ) ≤ R*n) (h : Standard μ (fun i ω => √n*g ω i))
    (hk : 0 ≤ K) (he : 0 < ε) : QuadTail μ g n K ε (rate R K ε n) := by
  intro F hf
  let e := (Fintype.equivFin ι).symm
  have ht := finite_bound (h.precomp e.injective) hn hr hk he hd (change_index e hf)
  refine risk_transfer ht fun ω hω => ?_
  change |((√n • g ω) ∘ e) ⬝ᵥ F.submatrix e e *ᵥ ((√n • g ω) ∘ e) -
    (F.submatrix e e).trace| ≤ n*ε at hω
  rw [change_form,rescale F (g ω) hn,abs_mul,abs_of_pos hn] at hω
  exact le_of_mul_le_mul_left hω hn

end RegularCapacity.Gaussian
end
