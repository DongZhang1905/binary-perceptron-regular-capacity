import RegularCapacity.Obstruction.Signing

/-!
# The finite minimum and the Lipschitz constant of the signing cost
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Obstruction

open Matrix MeasureTheory Filter Topology
open Spectral

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {m n L : ℝ} {A B : Matrix ι κ ℝ} {x y : κ → ℝ}
open scoped Classical

def score (m n : ℝ) (A : Matrix ι κ ℝ) (x : κ → ℝ) (s : κ → Bool) :=
  gap x (signing s)/√n + violation m (A *ᵥ signing s)

def cost (m n : ℝ) (A : Matrix ι κ ℝ) (x : κ → ℝ) :=
  Finset.univ.inf' Finset.univ_nonempty (score m n A x)

theorem exists_signing (m n : ℝ) (A : Matrix ι κ ℝ) (x : κ → ℝ) :
    ∃ s, cost m n A x = score m n A x s := by
  obtain ⟨s,_,h⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (score m n A x)
  exact ⟨s,h⟩

theorem cost_le (m n : ℝ) (A : Matrix ι κ ℝ) (x : κ → ℝ) (s : κ → Bool) :
    cost m n A x ≤ score m n A x s :=
  Finset.inf'_le _ (Finset.mem_univ s)

theorem cost_nonneg (hm : 0 < m) (n : ℝ) (A : Matrix ι κ ℝ) (x : κ → ℝ) :
    0 ≤ cost m n A x := by
  obtain ⟨s,h⟩ := exists_signing m n A x
  rw [h]
  exact add_nonneg (div_nonneg (length_nonneg _) (Real.sqrt_nonneg _)) (violation_nonneg hm _)

theorem cost_of_near {b : ℝ} (hn : 0 < n) (s : κ → Bool)
    (h : gap x (signing s) ≤ b*√n) (hd : violation m (A *ᵥ signing s) ≤ b) :
    cost m n A x ≤ 2*b :=
  (cost_le _ _ _ _ s).trans ((add_le_add ((div_le_iff₀ (Real.sqrt_pos.2 hn)).2 h) hd).trans
    (by rw [two_mul]))

def LipschitzOutput (n L : ℝ) (F : Matrix ι κ ℝ → κ → ℝ) :=
  ∀ U V, gap (F U) (F V) ≤ L*√n*normF (U-V)

def modulus (m n L : ℝ) := L+√n/√m

theorem modulus_pos (hm : 0 < m) (hn : 0 < n) (hl : 0 ≤ L) : 0 < modulus m n L := by
  unfold modulus
  positivity

theorem cost_diff (hm : 0 < m) (hn : 0 < n) (hc : (Fintype.card ι : ℝ) = m)
    (hd : (Fintype.card κ : ℝ) = n) {F : Matrix ι κ ℝ → κ → ℝ}
    (hF : LipschitzOutput n L F) (A B : Matrix ι κ ℝ) :
    cost m n A (F A) - cost m n B (F B) ≤ modulus m n L*normF (A-B) := by
  obtain ⟨s,h⟩ := exists_signing m n B (F B)
  have ht := (triangle (F A) (F B) (signing s)).trans (add_le_add (hF A B) le_rfl)
  have hd1 := div_le_div_of_nonneg_right ht (Real.sqrt_nonneg n)
  rw [add_div,show L*√n*normF (A-B)/√n = L*normF (A-B) by field_simp] at hd1
  have hv := violation_triangle hm hc (A *ᵥ signing s) (B *ᵥ signing s)
  rw [gap,← sub_mulVec] at hv
  have ha := action (A-B) (signing s)
  rw [signed_length,hd] at ha
  have hd2 := hv.trans (add_le_add le_rfl (div_le_div_of_nonneg_right ha (Real.sqrt_nonneg _)))
  rw [h]
  apply (sub_le_sub (cost_le m n A (F A) s) le_rfl).trans
  unfold score modulus
  simp only [div_eq_mul_inv] at hd1 hd2 ⊢
  linarith only [hd1,hd2]

end RegularCapacity.Obstruction
end
