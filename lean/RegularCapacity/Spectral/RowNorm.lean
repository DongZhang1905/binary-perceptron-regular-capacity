import RegularCapacity.Spectral.RowIntegral

/-!
# Operator norm of the instantaneous noise map and row diffusion
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Spectral

open MeasureTheory Filter Topology Set
open Matrix
open scoped Real
variable {ι κ : Type*} [Fintype ι] [Fintype κ] {n L : ℝ}

theorem square_sum (x y : ι → ℝ) : energy (x+y) ≤ 2*(energy x + energy y) := by
  unfold energy
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Pi.add_apply]
  linarith only [sq_nonneg (x i-y i)]

theorem bounded_vector {x : ι → ℝ} (hx : ∀ i, ‖x i‖ ≤ L) :
    energy x ≤ (Fintype.card ι : ℝ) * L^2 := by
  have hi (i : ι) (_ : i ∈ Finset.univ) : x i ^ 2 ≤ L^2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (hx i) 2
    rwa [Real.norm_eq_abs,sq_abs] at h
  refine (Finset.sum_le_sum hi).trans ?_
  simp

variable [DecidableEq ι]

theorem noise_norm (hn : 0 < n) (x : κ → ℝ) (y : ι → ℝ) :
    energy ((noiseMatrix n x)ᵀ *ᵥ y) = energy x / n * energy y := by
  have he (i : ι) (j : κ) : ((noiseMatrix n x)ᵀ *ᵥ y) (i,j) = x j / √n * y i := by
    simp [mulVec,dotProduct,noiseMatrix,ite_mul]
  unfold energy
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [he,mul_pow,div_pow,Real.sq_sqrt hn.le,← Finset.sum_mul,← Finset.sum_div]

theorem noise_bound (hn : 0 < n) {x : κ → ℝ} (hx : energy x ≤ n) :
    Bound (noiseMatrix (ι := ι) n x)ᵀ 1 := by
  intro y
  rw [noise_norm hn]
  exact mul_le_mul_of_nonneg_right ((div_le_one hn).2 hx) (energy_nonneg _)

theorem row_bound {K : ℝ} {A : Matrix ι κ ℝ} {V : Matrix κ (ι × κ) ℝ}
    {x : κ → ℝ} (hn : 0 < n) (hx : energy x ≤ n) (hA : Bound A K) (hk : 0 ≤ K)
    (hv : Bound Vᵀ (L^2)) :
    Bound (A*V + noiseMatrix n x)ᵀ (2*(L^2*K+1)) := by
  intro y
  rw [transpose_add,transpose_mul,add_mulVec]
  have hu := hv.mul (hA.transpose hk) (sq_nonneg _)
  exact (square_sum _ _).trans <| by
    have hb := add_le_add (hu y) (noise_bound hn hx y)
    linarith only [hb]

end RegularCapacity.Spectral
end
