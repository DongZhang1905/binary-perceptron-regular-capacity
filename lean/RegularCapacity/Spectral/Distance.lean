import RegularCapacity.Spectral.Frobenius
import RegularCapacity.Spectral.Trial

/-!
# Distance to a set of matrices

The set need not be closed or measurable. Its nonemptiness is enough
for the distance function and the approximation by a nearby point.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Spectral

open Matrix

variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]

def flat (A : Matrix ι κ ℝ) (p : κ × ι) := A p.2 p.1

theorem energy_flat (A : Matrix ι κ ℝ) : energy (flat A) = frobSq A := by
  simp only [energy,flat,Fintype.sum_prod_type,frobSq,transpose_apply]

theorem energy_triangle (x y : ι → ℝ) :
    √(energy (x+y)) ≤ √(energy x) + √(energy y) := by
  have hx := energy_nonneg x
  have hy := energy_nonneg y
  have he := (le_abs_self _).trans (Real.abs_le_sqrt (sq_dot_le x y))
  rw [Real.sqrt_mul hx] at he
  have hh := energy_add x y 1
  rw [one_smul] at hh
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.sq_sqrt (energy_nonneg _),add_sq,Real.sq_sqrt hx,Real.sq_sqrt hy]
  linarith

theorem frob_triangle (A B C : Matrix ι κ ℝ) :
    √(frobSq (A-C)) ≤ √(frobSq (A-B)) + √(frobSq (B-C)) := by
  rw [← energy_flat,← energy_flat,← energy_flat,
    show flat (A-C) = flat (A-B) + flat (B-C) by
      rw [← sub_add_sub_cancel A B C]; rfl]
  exact energy_triangle _ _

def setDistance (P : Matrix ι κ ℝ → Prop) (A : Matrix ι κ ℝ) :=
  sInf ((fun B => √(frobSq (A-B))) '' {B | P B})

variable {P : Matrix ι κ ℝ → Prop} {A B : Matrix ι κ ℝ}

theorem setDistance_le (h : P B) (A : Matrix ι κ ℝ) :
    setDistance P A ≤ √(frobSq (A-B)) := by
  refine csInf_le ?_ ⟨B,h,rfl⟩
  refine ⟨0,?_⟩
  rintro _ ⟨C,_,rfl⟩
  exact Real.sqrt_nonneg _

theorem setDistance_nonneg (he : ∃ A, P A) (B : Matrix ι κ ℝ) : 0 ≤ setDistance P B := by
  obtain ⟨A,ha⟩ := he
  refine le_csInf ⟨_,⟨A,ha,rfl⟩⟩ ?_
  rintro _ ⟨C,_,rfl⟩
  exact Real.sqrt_nonneg _


theorem setDistance_zero (h : P A) : setDistance P A = 0 := by
  refine le_antisymm ?_ (setDistance_nonneg ⟨A,h⟩ _)
  simpa [frobSq,energy] using setDistance_le h A

theorem setDistance_sub (he : ∃ A, P A) (A B : Matrix ι κ ℝ) :
    setDistance P A - setDistance P B ≤ √(frobSq (A-B)) := by
  rw [sub_le_comm]
  obtain ⟨C,hc⟩ := he
  refine le_csInf ⟨_,⟨C,hc,rfl⟩⟩ ?_
  rintro _ ⟨D,hd,rfl⟩
  rw [sub_le_iff_le_add']
  exact (setDistance_le hd A).trans (frob_triangle A B D)

theorem setDistance_lipschitz (he : ∃ A, P A) (A B : Matrix ι κ ℝ) :
    |setDistance P A-setDistance P B| ≤ √(frobSq (A-B)) := by
  refine abs_sub_le_iff.mpr ⟨setDistance_sub he A B,?_⟩
  rw [frobSq_sub_comm]
  exact setDistance_sub he B A

theorem setDistance_point (he : ∃ A, P A) {r : ℝ} (hr : setDistance P A < r) :
    ∃ B, P B ∧ frobSq (A-B) ≤ r^2 := by
  by_contra! hn
  apply hr.not_ge
  obtain ⟨C,hc⟩ := he
  refine le_csInf ⟨_,⟨C,hc,rfl⟩⟩ ?_
  rintro _ ⟨D,hd,rfl⟩
  exact (le_abs_self _).trans (Real.abs_le_sqrt (hn D hd).le)

end RegularCapacity.Spectral
end
