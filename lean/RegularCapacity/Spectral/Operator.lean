import RegularCapacity.Spectral.Noise
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Real matrix energy estimates and spectral coordinates

An energy multiplier is a bound on the square of the Euclidean
operator norm. It composes without introducing additional square roots.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Spectral

open Matrix

variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]

theorem energy_dot (v : ι → ℝ) : energy v = v ⬝ᵥ v := by simp only [energy,dotProduct,sq]

theorem sq_dot_le (v w : ι → ℝ) : (v ⬝ᵥ w)^2 ≤ energy v * energy w :=
  Finset.sum_mul_sq_le_sq_mul_sq _ v w

theorem energy_mul (A : Matrix ι κ ℝ) (x : κ → ℝ) :
    energy (A *ᵥ x) = x ⬝ᵥ (Aᵀ*A) *ᵥ x := by
  rw [energy_dot,← mulVec_mulVec,dotProduct_transpose_mulVec]

def Bound (A : Matrix ι κ ℝ) (K : ℝ) := ∀ x, energy (A *ᵥ x) ≤ K * energy x

variable {A : Matrix ι κ ℝ} {B : Matrix κ ν ℝ} {K J : ℝ}

theorem Bound.mono (h : Bound A K) (hh : K ≤ J) : Bound A J :=
  fun x => (h x).trans (mul_le_mul_of_nonneg_right hh (energy_nonneg x))

theorem Bound.mul (ha : Bound A K) (hb : Bound B J) (hk : 0 ≤ K) :
    Bound (A*B) (K*J) := by
  intro x
  rw [← mulVec_mulVec,mul_assoc]
  exact (ha _).trans (mul_le_mul_of_nonneg_left (hb x) hk)

theorem Bound.transpose (ha : Bound A K) (hk : 0 ≤ K) : Bound Aᵀ K := by
  intro x
  let y := Aᵀ *ᵥ x
  have h : energy y ^ 2 ≤ energy x * (K * energy y) := by
    have he : energy y = x ⬝ᵥ A *ᵥ y := by
      rw [energy_dot,← dotProduct_transpose_mulVec,transpose_transpose]
    calc
      _ = (x ⬝ᵥ A *ᵥ y)^2 := congrArg (fun z : ℝ => z^2) he
      _ ≤ _ := (sq_dot_le x _).trans (mul_le_mul_of_nonneg_left (ha y) (energy_nonneg x))
  change energy y ≤ K * energy x
  rcases (energy_nonneg y).eq_or_lt with hz|hz
  · rw [← hz]; exact mul_nonneg hk (energy_nonneg x)
  apply le_of_mul_le_mul_right _ hz
  linarith

theorem bound_diag [DecidableEq ι] {d : ι → ℝ} (h : ∀ i, d i ^ 2 ≤ K) :
    Bound (diagonal d) K := by
  intro x
  simp only [energy,mulVec_diagonal,mul_pow,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)

theorem isometry_energy [DecidableEq κ] (ha : Aᵀ * A = 1) (x : κ → ℝ) :
    energy (A *ᵥ x) = energy x := by
  rw [energy_mul,ha,one_mulVec,energy_dot]

theorem isometry_bound [DecidableEq κ] (ha : Aᵀ * A = 1) : Bound A 1 :=
  fun x => by rw [isometry_energy ha,one_mul]

def frobSq (A : Matrix ι κ ℝ) := ∑ j, energy (Aᵀ j)

theorem frobSq_trace (A : Matrix ι κ ℝ) : frobSq A = (Aᵀ * A).trace := by
  simp only [frobSq,energy,trace,diag_apply,Matrix.mul_apply,transpose_apply,sq]

theorem frobSq_transpose (A : Matrix ι κ ℝ) : frobSq Aᵀ = frobSq A := by
  rw [frobSq_trace,frobSq_trace,transpose_transpose,trace_mul_comm]

theorem Bound.frob_left (ha : Bound A K) (B : Matrix κ ν ℝ) :
    frobSq (A*B) ≤ K * frobSq B := by
  unfold frobSq
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have he : (A*B)ᵀ j = A *ᵥ Bᵀ j := by ext i; simp [Matrix.mul_apply,mulVec,dotProduct]
  rw [he]
  exact ha _

theorem Bound.frob_right (ha : Bound A K) (hk : 0 ≤ K) (B : Matrix ν ι ℝ) :
    frobSq (B*A) ≤ K * frobSq B := by
  rw [← frobSq_transpose,transpose_mul,← frobSq_transpose B]
  exact (ha.transpose hk).frob_left _


variable [DecidableEq ι] {F : Matrix ι ι ℝ}

/-- A real orthogonal diagonalization with an arbitrary indexing of the eigenvalues. -/
structure Spectrum (F : Matrix ι ι ℝ) where
  U : Matrix ι ι ℝ
  d : ι → ℝ
  left : Uᵀ * U = 1
  right : U * Uᵀ = 1
  repr : F = U * diagonal d * Uᵀ

def spectral (h : F.IsHermitian) : Spectrum F where
  U := h.eigenvectorUnitary
  d := h.eigenvalues
  left := by
    simpa only [star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial]
      using h.eigenvectorUnitary.property.1
  right := by
    simpa only [star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial]
      using h.eigenvectorUnitary.property.2
  repr := by
    simpa [Unitary.conjStarAlgAut_apply,star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using h.spectral_theorem

namespace Spectrum

variable (s : Spectrum F)

def applyDiag (f : ι → ℝ) := s.U * diagonal f * s.Uᵀ

theorem apply_self : s.applyDiag s.d = F := s.repr.symm

theorem apply_one : s.applyDiag (fun _ => 1) = 1 := by
  rw [applyDiag,diagonal_one,Matrix.mul_one,s.right]

theorem apply_add (f g : ι → ℝ) :
    s.applyDiag f + s.applyDiag g = s.applyDiag (fun i => f i + g i) := by
  rw [applyDiag,applyDiag,← Matrix.add_mul,← Matrix.mul_add,diagonal_add]
  rfl

theorem apply_mul (f g : ι → ℝ) :
    s.applyDiag f * s.applyDiag g = s.applyDiag (fun i => f i * g i) := by
  unfold applyDiag
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ s.Uᵀ s.U,
    s.left,Matrix.mul_one,Matrix.mul_assoc _ (diagonal f),diagonal_mul_diagonal]

theorem apply_symm (f : ι → ℝ) : (s.applyDiag f)ᵀ = s.applyDiag f := by
  simp only [applyDiag,transpose_mul,transpose_transpose,diagonal_transpose,Matrix.mul_assoc]

theorem apply_trace (f : ι → ℝ) : (s.applyDiag f).trace = ∑ i, f i := by
  rw [applyDiag,trace_mul_cycle,s.left,Matrix.one_mul,trace_diagonal]

theorem apply_bound {f : ι → ℝ} (h : ∀ i, f i ^ 2 ≤ K) : Bound (s.applyDiag f) K := by
  intro x
  rw [applyDiag,← mulVec_mulVec,← mulVec_mulVec,isometry_energy s.left]
  apply (bound_diag h _).trans
  rw [isometry_energy (A := s.Uᵀ) (by rw [transpose_transpose,s.right])]

theorem apply_factor {f : ι → ℝ} (h : ∀ i, 0 ≤ f i) :
    ∃ W : Matrix ι ι ℝ, s.applyDiag f = Wᵀ * W := by
  refine ⟨s.applyDiag (fun i => √(f i)),?_⟩
  rw [s.apply_symm,s.apply_mul]
  congr 1
  exact funext fun i => (Real.mul_self_sqrt (h i)).symm

end Spectrum

end RegularCapacity.Spectral
end
