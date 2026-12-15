import RegularCapacity.Obstruction.Clipping

/-!
# Terminal column energy and row deficit from a small cost
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Obstruction

open Matrix MeasureTheory Filter Topology
open Spectral

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {m n L : ℝ} {A B : Matrix ι κ ℝ} {x y : κ → ℝ}
theorem near_signing (hm : 0 < m) (hn : 0 < n) (A : Matrix ι κ ℝ) (x : κ → ℝ) :
    ∃ s, gap x (signing s) ≤ cost m n A x*√n ∧
      violation m (A *ᵥ signing s) ≤ cost m n A x := by
  obtain ⟨s,h⟩ := exists_signing m n A x
  refine ⟨s,?_,?_⟩ <;> rw [h,score]
  · exact (div_le_iff₀ (Real.sqrt_pos.2 hn)).1
      (le_add_of_nonneg_right (violation_nonneg hm _))
  · exact le_add_of_nonneg_left (div_nonneg (length_nonneg _) (Real.sqrt_nonneg _))

theorem square_deficit (hm : 0 < m) (hn : 0 < n) (hd : (Fintype.card κ : ℝ) = n)
    (A : Matrix ι κ ℝ) (x : κ → ℝ) (hx : ∀ j, |x j| ≤ 1) :
    |energy x/n - 1| ≤ 2*cost m n A x := by
  have hu : energy x ≤ n := by
    calc
      _ ≤ ∑ _ : κ, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
        rw [← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) (hx j) 2).trans (by norm_num)
      _ = n := by simpa using hd
  obtain ⟨s,h,_⟩ := near_signing hm hn A x
  have ht := near_length (signing s) x
  rw [gap_comm,signed_length,hd] at ht
  have hh := mul_le_mul_of_nonneg_right (ht.trans (add_le_add h le_rfl)) (Real.sqrt_nonneg n)
  rw [add_mul,mul_assoc,Real.mul_self_sqrt hn.le] at hh
  rw [abs_of_nonpos (sub_nonpos.2 ((div_le_one hn).2 hu)),neg_sub, sub_le_comm]
  apply (le_div_iff₀ hn).2
  nlinarith [sq_nonneg (length x-√n),length_sq x,Real.sq_sqrt hn.le]

theorem row_deficit (hm : 0 < m) (hn : 0 < n) (hc : (Fintype.card ι : ℝ) = m)
    {K : ℝ} (h : Bound A K) (hk : 0 ≤ K) (x : κ → ℝ) :
    violation m (A *ᵥ x) ≤ (1 + √K*√n/√m)*cost m n A x := by
  obtain ⟨s,hs,hr⟩ := near_signing hm hn A x
  have ht := violation_triangle hm hc (A *ᵥ x) (A *ᵥ signing s)
  rw [gap,← mulVec_sub] at ht
  have hv := (bounded h hk _).trans (mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _))
  apply (ht.trans (add_le_add hr (div_le_div_of_nonneg_right hv (Real.sqrt_nonneg _)))).trans
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact le_of_eq (by ring)

end RegularCapacity.Obstruction
end
