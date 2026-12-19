import RegularCapacity.Gordon.Score

/-!
# The partial derivative is monotone when its own row stays fixed
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Gordon

open Filter Topology Set
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def other (n : ℕ) (X : I → J → ℝ) (i : I) :=
  ∏ k ∈ Finset.univ.erase i, row n (X k)

def localSlope (n : ℕ) (x : J → ℝ) (j : J) :=
  (∏ k ∈ Finset.univ.erase j, cut n (x k)) * slope n (x j)

def weight (n : ℕ) (X : I → J → ℝ) (i : I) (j : J) :=
  other n X i * localSlope n (X i) j

theorem local_range (n : ℕ) (x : J → ℝ) (j : J) :
    localSlope n x j ∈ Icc (0:ℝ) (n^2) := by
  have h := prod_range (Finset.univ.erase j) (fun k => cut_range n (x k))
  obtain ⟨ha,hb⟩ := slope_range n (x j)
  exact ⟨mul_nonneg h.1 ha,(mul_le_of_le_one_left ha h.2).trans hb⟩

theorem weight_range (n : ℕ) (X : I → J → ℝ) (i : I) (j : J) :
    weight n X i j ∈ Icc (0:ℝ) (n^2) := by
  have h := prod_range (Finset.univ.erase i) (fun k => row_range n (X k))
  obtain ⟨ha,hb⟩ := local_range n (X i) j
  exact ⟨mul_nonneg h.1 ha,(mul_le_of_le_one_left ha h.2).trans hb⟩

theorem weight_cont (n : ℕ) (i : I) (j : J) :
    Continuous (fun X : I → J → ℝ => weight n X i j) := by
  have h (k : J) : Continuous (fun X : I → J → ℝ => X i k) :=
    (continuous_apply k).comp (continuous_apply i)
  exact (continuous_finsetProd (Finset.univ.erase i)
    (fun k _ => (row_cont n).comp (continuous_apply k))).mul
    ((continuous_finsetProd (Finset.univ.erase j) (fun k _ => (cut_cont n).comp (h k))).mul
      ((slope_cont n).comp (h j)))

theorem weight_mono (n : ℕ) (i : I) (j : J) {X Y : I → J → ℝ}
    (hs : X i = Y i) (h : ∀ k l, X k l ≤ Y k l) :
    weight n X i j ≤ weight n Y i j := by
  rw [weight,weight,hs]
  exact mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀
    (fun k _ => (row_range n (X k)).1) fun k _ => row_mono n (h k))
      (local_range n (Y i) j).1

theorem row_deriv (n : ℕ) {x : ℝ → J → ℝ} {v : J → ℝ} {t : ℝ}
    (h : ∀ j, HasDerivAt (fun r => x r j) (v j) t) :
    HasDerivAt (fun r => row n (x r)) (∑ j, localSlope n (x t) j * v j) t := by
  have he := (HasDerivAt.fun_finsetProd (u := Finset.univ)
    (fun j _ => (cut_deriv n (x t j)).comp t (h j))).const_sub 1
  simpa only [row,Function.comp_apply,smul_eq_mul,neg_mul,mul_neg,← Finset.sum_neg_distrib,
    neg_neg,localSlope,mul_assoc] using he

theorem score_deriv (n : ℕ) {X : ℝ → I → J → ℝ} {V : I → J → ℝ} {t : ℝ}
    (h : ∀ i j, HasDerivAt (fun r => X r i j) (V i j) t) :
    HasDerivAt (fun r => score n (X r)) (∑ i, ∑ j, weight n (X t) i j * V i j) t := by
  have he := HasDerivAt.fun_finsetProd (u := Finset.univ)
    (fun i _ => row_deriv n (x := fun r => X r i) (h i))
  simpa only [score,smul_eq_mul,Finset.mul_sum,weight,other,mul_assoc] using he

end RegularCapacity.Gordon
end
