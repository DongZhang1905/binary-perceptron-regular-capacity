import RegularCapacity.Endpoint.Diffusion

/-!
# Removing the frozen diffusion

Only an upper bound for the difference of two weighted row energies
is needed. Young's inequality with a free positive parameter avoids
taking square roots of bracket increments. The parameter is fixed
before the mesh is refined.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Endpoint

open Spectral

open Matrix

variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
variable {d e : ι → ℝ} {n δ D K B α β : ℝ}

theorem one_sided (hp : 0 < δ) (x y : ℝ) :
    x^2-y^2 ≤ δ*x^2+(x-y)^2/δ := by
  rw [← sub_le_iff_le_add',le_div_iff₀ hp]
  nlinarith [sq_nonneg (δ*x-(x-y)),mul_nonneg hp.le (sq_nonneg (x-y))]

theorem energy_change (hp : 0 < δ) (x y : ν → ℝ) :
    energy x-energy y ≤ δ*energy x+energy (x-y)/δ := by
  simpa only [energy,Pi.sub_apply,Finset.mul_sum,Finset.sum_div,Finset.sum_add_distrib,
    Finset.sum_sub_distrib] using Finset.sum_le_sum (s := Finset.univ)
      (fun j _ => one_sided hp (x j) (y j))

theorem weighted_change (hp : 0 < δ) (hd : ∀ i, d i ∈ Set.Icc 0 D) (he : ∀ i, d i ≤ e i)
    (F R : Matrix ι ν ℝ) :
    (∑ i, d i * energy (F i)) - (∑ i, e i * energy (R i)) ≤
       D * (δ*frobSq F+frobSq (F-R)/δ) := by
  rw [← frob_rows,← frob_rows]
  simp only [Finset.mul_sum,Finset.sum_div,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  calc
    _ ≤ d i * (energy (F i)-energy (R i)) := by
      rw [mul_sub]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_right (he i) (energy_nonneg _)) _
    _ ≤ d i * (δ*energy (F i)+energy (F i - R i)/δ) :=
      mul_le_mul_of_nonneg_left (energy_change hp _ _) (hd i).1
    _ ≤ _ := mul_le_mul_of_nonneg_right (hd i).2 (add_nonneg (mul_nonneg hp.le
      (energy_nonneg _)) (div_nonneg (energy_nonneg _) hp.le))

variable [DecidableEq ι] {A A' : Matrix ι κ ℝ} {x x' : κ → ℝ}

def weightedRows (n : ℝ) (d : ι → ℝ) (A : Matrix ι κ ℝ) (V : Matrix κ (ι × κ) ℝ)
    (x : κ → ℝ) : ℝ := avg n (fun i => d i*energy (diffusion n A V x i))

theorem unfreeze (hn : 0 < n) (hp : 0 < δ) (hD : 0 ≤ D)
    (hd : ∀ i, d i ∈ Set.Icc 0 D) (he : ∀ i, d i ≤ e i)
    (ha : Bound A K) (hx : energy x/n ≤ B)
    (ha' : Bound (A-A') α) (hx' : energy (x-x')/n ≤ β)
    (V : Matrix κ (ι × κ) ℝ) :
    weightedRows n d A V x - weightedRows n e A' V x' ≤
      2*D*((δ*K+α/δ)*(frobSq V/n) + (Fintype.card ι : ℝ)/n*(δ*B+β/δ)) := by
  have h₀ := weighted_change hp hd he (diffusion n A V x) (diffusion n A' V x')
  rw [diffusion_diff] at h₀
  have h₁ := (diffusion_size hn ha V x).trans
    (show _ ≤ 2*(K*frobSq V+Fintype.card ι*B) from
      mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hx
        (Nat.cast_nonneg _))) (by norm_num))
  have h₂ := (diffusion_size hn ha' V (x-x')).trans
    (show _ ≤ 2*(α*frobSq V+Fintype.card ι*β) from
      mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hx'
        (Nat.cast_nonneg _))) (by norm_num))
  unfold weightedRows avg
  rw [← sub_div]
  apply (div_le_div_of_nonneg_right (h₀.trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left h₁ hp.le)
      (div_le_div_of_nonneg_right h₂ hp.le)) hD)) hn.le).trans
  exact le_of_eq (by ring)

end RegularCapacity.Endpoint
end
