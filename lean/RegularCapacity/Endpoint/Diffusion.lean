import RegularCapacity.Endpoint.Frozen

/-!
# Diffusion on one clock block

The row diffusion uses the design in physical time. Freezing it at
positive time p allows both the design and the column vector to be
divided by the same square root, leaving the drift unchanged.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Endpoint

open Spectral

open Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
variable {n p K : ℝ} {A : Matrix ι κ ℝ}

def diffusion (n : ℝ) (A : Matrix ι κ ℝ) (V : Matrix κ (ι × κ) ℝ) (x : κ → ℝ) :=
  A*V + noiseMatrix (ι := ι) n x

omit [DecidableEq ι] in
theorem frob_rows (A : Matrix ι κ ℝ) : (∑ i, energy (A i)) = frobSq A := by
  simpa only [frobSq,transpose_transpose] using frobSq_transpose A

theorem noise_energy (hn : 0 < n) (x : κ → ℝ) (i : ι) :
    energy (noiseMatrix (ι := ι) n x i) = energy x/n := by
  simp [energy,Fintype.sum_prod_type,noiseMatrix,ite_pow,Finset.sum_ite_irrel,
    div_pow,Real.sq_sqrt hn.le,Finset.sum_div]

theorem diffusion_size (hn : 0 < n) (ha : Bound A K)
    (V : Matrix κ (ι × κ) ℝ) (x : κ → ℝ) :
    frobSq (diffusion n A V x) ≤
      2*(K*frobSq V + Fintype.card ι * (energy x/n)) := by
  have hs := frobSq_sub (A*V) (-(noiseMatrix (ι := ι) n x))
  rw [sub_neg_eq_add,← frob_rows (-(noiseMatrix (ι := ι) n x))] at hs
  have he (i : ι) : energy ((-(noiseMatrix (ι := ι) n x)) i) = energy x/n := by
    rw [← noise_energy hn x i]
    simp only [energy,Matrix.neg_apply,neg_sq]
  simp only [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hs
  unfold diffusion
  linarith only [hs,ha.frob_left V]

omit [Fintype ι] in
theorem diffusion_diff (n : ℝ) (A B : Matrix ι κ ℝ)
    (V : Matrix κ (ι × κ) ℝ) (x y : κ → ℝ) :
    diffusion n A V x - diffusion n B V y = diffusion n (A-B) V (x-y) := by
  have he : noiseMatrix (ι := ι) n (x-y) = noiseMatrix n x - noiseMatrix n y := by
    ext i a
    simp only [noiseMatrix,Matrix.of_apply,Matrix.sub_apply,Pi.sub_apply,sub_div]
    split_ifs <;> simp
  rw [diffusion,diffusion,diffusion,he,Matrix.sub_mul]
  abel

omit [Fintype ι] in
theorem diffusion_scale (a n : ℝ) (A : Matrix ι κ ℝ)
    (V : Matrix κ (ι × κ) ℝ) (x : κ → ℝ) :
    diffusion n (a • A) V (a • x) = a • diffusion n A V x := by
  have he : noiseMatrix (ι := ι) n (a • x) = a • noiseMatrix n x := by
    ext i b
    simp only [noiseMatrix,Matrix.of_apply,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,
      mul_ite,mul_zero,mul_div_assoc]
  rw [diffusion,diffusion,he,Matrix.smul_mul,smul_add]

theorem scaled_row (hp : 0 < p) (n : ℝ) (A : Matrix ι κ ℝ)
    (V : Matrix κ (ι × κ) ℝ) (x : κ → ℝ) (i : ι) :
    p * energy (diffusion n ((√p)⁻¹ • A) V ((√p)⁻¹ • x) i) =
      energy (diffusion n A V x i) := by
  rw [diffusion_scale]
  change p * energy ((√p)⁻¹ • diffusion n A V x i) = _
  rw [energy_smul,inv_pow,Real.sq_sqrt hp.le,mul_inv_cancel_left₀ hp.ne']

omit [Fintype ι] [DecidableEq ι] in
theorem clock_product (hp : 0 < p) (n T t P : ℝ) (x : κ → ℝ) :
    (p+P)*(t+T)-p*t =
    p*(T+energy ((√p)⁻¹ • x)/n*P) + P*(T+(t-energy x/n)) := by
  rw [energy_smul,inv_pow,Real.sq_sqrt hp.le]
  simp only [div_eq_mul_inv]
  field_simp
  ring

end RegularCapacity.Endpoint
end
