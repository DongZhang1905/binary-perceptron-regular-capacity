import RegularCapacity.Gaussian.Bilinear
import RegularCapacity.Gaussian.Linear
import RegularCapacity.Gaussian.Entries

/-!
# Subgaussian tails of rectangular bilinear forms in the scaled design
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
variable {σ : NNReal} {u c : ℝ}

structure SubEntries (μ : Measure Ω) (A : Ω → Matrix ι κ ℝ) (n : ℝ) (σ : NNReal) : Prop where
  indep : iIndepFun (fun p : ι × κ => fun ω => √n * A ω p.1 p.2) μ
  mgf : ∀ i j, HasSubgaussianMGF (fun ω => √n * A ω i j) σ μ

omit [Fintype ι] [Fintype κ] in
theorem Entries.sub (ha : Entries μ A n) : SubEntries μ A n 1 :=
  ⟨ha.standard.indep, fun i j => ha.standard.subgaussian (i,j)⟩

open scoped InnerProductSpace Classical

def lin (B : Matrix ι κ ℝ) := B.toEuclideanLin.toContinuousLinearMap

theorem compute (B : Matrix ι κ ℝ) (x : Space κ) (y : Space ι) (n : ℝ) :
    (∑ p : ι × κ, (y p.1*x p.2)*(√n*B p.1 p.2)) = √n * ⟪y,lin B x⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, Fintype.sum_prod_type]
  change _ = √n * ((B *ᵥ x.ofLp) ⬝ᵥ star y.ofLp)
  simp only [mulVec,dotProduct,Pi.star_apply,star_trivial,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem coefficients {x : Space κ} {y : Space ι} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    energy (fun p : ι × κ => y p.1*x p.2) ≤ 1 := by
  have he : energy (fun p : ι × κ => y p.1*x p.2) = ‖y‖^2*‖x‖^2 := by
    rw [norm_sq,norm_sq]
    simp only [energy,Fintype.sum_prod_type,mul_pow,← Finset.mul_sum,← Finset.sum_mul]
  rw [he]
  exact (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)).trans
    (pow_le_one₀ (norm_nonneg _) hy)

theorem SubEntries.point (ha : SubEntries μ A n σ)
    {x : Space κ} {y : Space ι} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    HasSubgaussianMGF (fun ω => √n*⟪y,lin (A ω) x⟫_ℝ) σ μ := by
  have h := weighted_sum ha.indep (fun p => ha.mgf p.1 p.2) (coefficients hx hy)
  simp only [compute] at h
  exact h

end RegularCapacity.Gaussian
end
