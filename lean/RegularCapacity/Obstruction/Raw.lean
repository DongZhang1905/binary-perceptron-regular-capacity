import RegularCapacity.Obstruction.Clipping

/-!
# Returning to unscaled Gaussian coordinates
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Obstruction

open Matrix MeasureTheory Filter Topology
open Spectral

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {m n L : ℝ} {A B : Matrix ι κ ℝ} {x y : κ → ℝ}
theorem normF_smul (r : ℝ) (A : Matrix ι κ ℝ) : normF (r • A) = |r| * normF A := by
  have he : frobSq (r • A) = r^2 * frobSq A := by
    simp only [frobSq,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => energy_smul r (Aᵀ j)
  rw [normF,he,Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,normF]

theorem continuous_F : Continuous (normF : Matrix ι κ ℝ → ℝ) := by
  apply Continuous.sqrt
  apply continuous_finsetSum
  intro j _
  apply continuous_finsetSum
  intro i _
  exact (continuous_id.matrix_elem i j).pow 2

theorem coord_bound (x : κ → ℝ) (j : κ) : |x j| ≤ length x :=
  Real.abs_le_sqrt (Finset.single_le_sum (s := Finset.univ)
    (f := fun k => x k ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j))

theorem continuous_output {F : Matrix ι κ ℝ → κ → ℝ} (hF : LipschitzOutput n L F)
    (j : κ) : Continuous (fun A => F A j) := by
  apply continuous_iff_continuousAt.2
  intro A
  apply tendsto_iff_dist_tendsto_zero.2
  have hh : Tendsto (fun B => L*√n*normF (B-A)) (𝓝 A) (𝓝 0) := by
    have he : normF (0 : Matrix ι κ ℝ) = 0 := by simp [normF,frobSq,energy]
    have ht : Continuous (fun B => L*√n*normF (B-A)) :=
      continuous_const.mul (continuous_F.comp (continuous_id.sub continuous_const))
    simpa only [sub_self,he,mul_zero] using ht.tendsto A
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun _ => dist_nonneg) (fun B => ?_)
  rw [Real.dist_eq]
  exact (coord_bound (F B - F A) j).trans (hF B A)

def raw (n : ℝ) (F : Matrix ι κ ℝ → κ → ℝ) (A : Matrix ι κ ℝ) :=
  clip (F ((√n)⁻¹ • A))

theorem raw_lipschitz (hn : 0 < n) {F : Matrix ι κ ℝ → κ → ℝ} (hF : LipschitzOutput n L F)
    (A B : Matrix ι κ ℝ) : gap (raw n F A) (raw n F B) ≤ L*normF (A-B) := by
  apply (clip_lipschitz hF ((√n)⁻¹ • A) ((√n)⁻¹ • B)).trans
  rw [← smul_sub,normF_smul,abs_of_pos (by positivity : 0 < (√n)⁻¹)]
  exact le_of_eq (by field_simp)

theorem raw_continuous {F : Matrix ι κ ℝ → κ → ℝ} (hF : LipschitzOutput n L F) (j : κ) :
    Continuous (fun A => raw n F A j) :=
  (continuous_output (clip_lipschitz hF) j).comp (continuous_const_smul (√n)⁻¹)

end RegularCapacity.Obstruction
end
