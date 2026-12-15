import RegularCapacity.Obstruction.Cost

/-!
# Cube projection lowers the signing cost
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Obstruction

open Matrix MeasureTheory Filter Topology
open Spectral

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {m n L : ℝ} {A B : Matrix ι κ ℝ} {x y : κ → ℝ}
def clip (x : κ → ℝ) (j : κ) : ℝ := -max (-(max (x j) (-1))) (-1)

omit [Fintype κ] in
theorem cube (x : κ → ℝ) (j : κ) : |clip x j| ≤ 1 := by
  unfold clip
  rw [abs_neg,abs_le]
  constructor
  · exact le_max_right _ _
  · exact max_le (neg_le.2 (le_max_right _ _)) (by norm_num)

omit [Fintype κ] in
theorem clip_signing (s : κ → Bool) : clip (signing s) = signing s := by
  ext j
  simp only [clip,signing]
  split <;> norm_num

theorem clip_gap (x y : κ → ℝ) : gap (clip x) (clip y) ≤ gap x y := by
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro j _
  rw [Pi.sub_apply,Pi.sub_apply,← sq_abs,← sq_abs (x j - y j)]
  apply pow_le_pow_left₀ (abs_nonneg _)
  rw [clip,clip,neg_sub_neg,abs_sub_comm]
  apply (abs_max_sub_max_le_abs _ _ _).trans
  rw [neg_sub_neg,abs_sub_comm]
  exact abs_max_sub_max_le_abs _ _ _

theorem clip_lipschitz {F : Matrix ι κ ℝ → κ → ℝ} (hF : LipschitzOutput n L F) :
    LipschitzOutput n L (fun A => clip (F A)) :=
  fun A B => (clip_gap _ _).trans (hF A B)

theorem clip_cost (m n : ℝ) (A : Matrix ι κ ℝ) (x : κ → ℝ) :
    cost m n A (clip x) ≤ cost m n A x := by
  obtain ⟨s,h⟩ := exists_signing m n A x
  rw [h]
  apply (cost_le _ _ _ _ s).trans
  have hg := clip_gap x (signing s)
  rw [clip_signing] at hg
  exact add_le_add (div_le_div_of_nonneg_right hg (Real.sqrt_nonneg _)) le_rfl

theorem flip (A B : Matrix ι κ ℝ) : normF (A-B) = normF (B-A) := by
  unfold normF frobSq energy
  congr 1
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  change (A i j-B i j)^2 = (B i j-A i j)^2
  ring

theorem lipschitz_cost (hm : 0 < m) (hn : 0 < n) (hc : (Fintype.card ι : ℝ) = m)
    (hd : (Fintype.card κ : ℝ) = n) {F : Matrix ι κ ℝ → κ → ℝ}
    (hF : LipschitzOutput n L F) (A B : Matrix ι κ ℝ) :
    |cost m n A (F A) - cost m n B (F B)| ≤ modulus m n L*normF (A-B) := by
  have h := cost_diff hm hn hc hd hF
  exact abs_sub_le_iff.2 ⟨h A B,by rw [flip]; exact h B A⟩

end RegularCapacity.Obstruction
end
