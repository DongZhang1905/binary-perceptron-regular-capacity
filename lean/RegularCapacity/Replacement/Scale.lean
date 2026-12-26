import RegularCapacity.Replacement.Backward

/-!
# Normalized products for the coupled design
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Replacement

open MeasureTheory Filter Topology Set
open Matrix ProbabilityTheory Spectral Sampling Obstruction
open Smoothing (normal)
open scoped Real
variable {m n k : ℕ} {u v : Vec n}
variable {Ω : Type*} [MeasurableSpace Ω]
variable {N : ℝ} {A : Rect m n} {x z : Vec m} {y : Vec n}

def rms (N : ℝ) (v : Vec n) := length v / √N
def av (N : ℝ) (u v : Vec n) := (u ⬝ᵥ v) / N
def unit (N : ℝ) (v : Vec n) := √N • axis v
def scaled (N : ℝ) (A : Rect m n) : Matrix (Fin m) (Fin n) ℝ := (√N)⁻¹ • Matrix.of A
def act (N : ℝ) (A : Rect m n) (y : Vec n) := scaled N A *ᵥ y

theorem act_apply (N : ℝ) (A : Rect m n) (y : Vec n) (i : Fin m) :
    act N A y i = (√N)⁻¹ * (A i ⬝ᵥ y) := by
  rw [act,scaled,smul_mulVec];rfl

theorem unit_eq (N : ℝ) (v : Vec n) : unit N v = (rms N v)⁻¹ • v := by
  rw [unit,axis,smul_smul,rms,inv_div,div_eq_mul_inv]

theorem act_unit (hN : 0 < N) (A : Rect m n) (v : Vec n) (i : Fin m) :
    act N A (unit N v) i = A i ⬝ᵥ axis v := by
  rw [act_apply,unit,dotProduct_smul,smul_eq_mul,inv_mul_cancel_left₀ (Real.sqrt_pos.mpr hN).ne']

theorem av_comm (N : ℝ) (v w : Vec n) : av N v w = av N w v := by
  rw [av,av,dotProduct_comm]

theorem adjoint (N : ℝ) (A : Rect m n) (x : Vec m) (y : Vec n) :
    av N x (act N A y) = av N (act N (flip A) x) y := by
  change _ = ((scaled N A)ᵀ *ᵥ x) ⬝ᵥ y / N
  rw [av,act,dotProduct_comm ((scaled N A)ᵀ *ᵥ x) y,dotProduct_transpose_mulVec]

theorem response (hN : 0 < N) (A : Rect m n) (v : Vec n) (z : Vec m) :
    act N (overwrite v A z) v = rms N v • z := by
  ext i
  rw [act_apply,overwrite,refresh,add_dotProduct,smul_dotProduct,smul_eq_mul,
    axis,dotProduct_smul,smul_dotProduct,smul_eq_mul,smul_eq_mul,← energy_dot,← length_sq,
    Pi.smul_apply,smul_eq_mul,rms]
  by_cases hv : length v = 0
  · have he := sq_dot_le (A i) v
    rw [← length_sq v,hv,zero_pow (by decide : 2 ≠ 0),mul_zero] at he
    rw [show A i ⬝ᵥ v = 0 from sq_eq_zero_iff.mp (le_antisymm he (sq_nonneg _)),hv]
    ring
  field_simp
  ring

end RegularCapacity.Replacement
end

/-!
# Exact response identities for one reverse step
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Replacement

open MeasureTheory Filter Topology Set
open Matrix ProbabilityTheory Spectral Sampling Obstruction
open Smoothing (normal)
open scoped Real
variable {m n k : ℕ} {u v : Vec n}
variable {Ω : Type*} [MeasurableSpace Ω]
variable {N : ℝ} {A : Rect m n} {x z : Vec m} {y : Vec n}

theorem outer (N : ℝ) (x : Vec m) (v y : Vec n) :
    (N⁻¹ • vecMulVec x v) *ᵥ y = av N v y • x := by
  rw [smul_mulVec,vecMulVec_mulVec]
  ext i
  change N⁻¹ * (x i * (v ⬝ᵥ y)) = ((v ⬝ᵥ y)/N)*x i
  rw [div_eq_mul_inv]
  ring

theorem rank (hN : 0 < N) (A : Rect m n) (v : Vec n) (z : Vec m) :
    scaled N (overwrite v A z) =
      scaled N A + N⁻¹ • vecMulVec (z-act N A (unit N v)) (unit N v) := by
  ext i j
  change (√N)⁻¹ * refresh (axis v) (A i) (z i) j =
    (√N)⁻¹ * A i j + N⁻¹ * ((z i-act N A (unit N v) i) * unit N v j)
  rw [act_unit hN,unit,Pi.smul_apply,smul_eq_mul,refresh,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have he := Real.sq_sqrt hN.le
  field_simp
  rw [he]
  ring

theorem direct (hN : 0 < N) (A : Rect m n) (v : Vec n) (z : Vec m) (y : Vec n) :
    act N (overwrite v A z) y =
      act N A y + av N (unit N v) y • (z - act N A (unit N v)) := by
  rw [act,rank hN,add_mulVec,outer]
  rfl

theorem reverse (hN : 0 < N) (A : Rect m n) (v : Vec n) (z x : Vec m) :
    act N (flip (overwrite v A z)) x = act N (flip A) x +
      (av N x z - av N (act N (flip A) x) (unit N v)) • unit N v := by
  change (scaled N (overwrite v A z))ᵀ *ᵥ x = _
  rw [rank hN,transpose_add,transpose_smul,transpose_vecMulVec,add_mulVec,outer,
    av_comm N (z - _),← adjoint]
  rw [av,dotProduct_sub,sub_div]
  rfl

end RegularCapacity.Replacement
end
