import RegularCapacity.Heat.Convex
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Quadratically regularized heat evolution and inversion of its gradient
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianDual

open MeasureTheory Filter Topology Set
open Heat (conv k kx kxx)
open scoped Real
variable {t x y z r a b d : ℝ}

structure Datum where
  f : ℝ → ℝ
  lip : LipschitzWith 1 f
  cv : ConvexOn ℝ univ f
  δ : ℝ
  pos : 0 < δ

namespace Datum
variable (D : Datum)

def cost (t z : ℝ) := conv k D.f t z + D.δ/2*(z^2+t)
def grad (t z : ℝ) := conv kx D.f t z + D.δ*z
def curvature (t z : ℝ) := conv kxx D.f t z + D.δ

theorem derivative (ht : 0 < t) (z : ℝ) :
    HasDerivAt (D.cost t) (D.grad t z) z := by
  have h := (Heat.first (Heat.of_lipschitz D.lip) ht z).add
    ((((hasDerivAt_id' z).pow 2).add_const t).const_mul (D.δ/2))
  convert h using 1 <;> try rfl
  unfold grad
  ring

theorem derivative₂ (ht : 0 < t) (z : ℝ) :
    HasDerivAt (D.grad t) (D.curvature t z) z := by
  have h := (Heat.second (Heat.of_lipschitz D.lip) ht z).add
    ((hasDerivAt_id' z).const_mul D.δ)
  rw [mul_one] at h
  exact h

theorem temporal (ht : 0 < t) (z : ℝ) :
    HasDerivAt (fun r => D.cost r z) (D.curvature t z/2) t := by
  have h := (Heat.equation (Heat.of_lipschitz D.lip) ht z).add
    (((hasDerivAt_id' t).const_add (z^2)).const_mul (D.δ/2))
  convert h using 1 <;> try rfl
  unfold curvature
  ring

theorem positive (ht : 0 < t) (z : ℝ) : 0 < D.curvature t z :=
  add_pos_of_nonneg_of_pos (Heat.nonneg D.lip D.cv ht z) D.pos

theorem increasing (ht : 0 < t) : StrictMono (D.grad t) :=
  fun _ _ h => add_lt_add_of_le_of_lt (Heat.monotone D.lip D.cv ht h.le)
    (mul_lt_mul_of_pos_left h D.pos)

theorem onto (ht : 0 < t) : Function.Surjective (D.grad t) := by
  intro x
  let a := (x-1)/D.δ
  let b := (x+1)/D.δ
  have hab : a ≤ b := div_le_div_of_nonneg_right (by linarith) D.pos.le
  have hc : Continuous (D.grad t) := continuous_iff_continuousAt.2
    fun z => (D.derivative₂ ht z).continuousAt
  have hx : x ∈ Icc (D.grad t a) (D.grad t b) := by
    have h₁ := (abs_le.mp (Heat.gradient_bound D.lip ht a)).2
    have h₂ := (abs_le.mp (Heat.gradient_bound D.lip ht b)).1
    simp only [mem_Icc,grad,a,b,mul_div_cancel₀ _ D.pos.ne'] at *
    constructor <;> linarith
  obtain ⟨z,_,hz⟩ := intermediate_value_Icc hab hc.continuousOn hx
  exact ⟨z,hz⟩

def arg (t x : ℝ) : ℝ := if ht : 0 < t then (D.onto ht x).choose else 0

theorem solved (ht : 0 < t) (x : ℝ) : D.grad t (D.arg t x) = x := by
  rw [arg,dite_eq_left ht]
  exact (D.onto ht x).choose_spec

end Datum

end RegularCapacity.GaussianDual
end
