import RegularCapacity.Columns.Laws
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The weak column equation

A test records a twice continuously differentiable function and
both derivatives. The parameter r is the initial remaining variance
in the rescaled equation. In the full variance clock r equals one.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Columns

open MeasureTheory Filter Topology Set
open Endpoint

structure Test where
  f : ℝ → ℝ
  d : ℝ → ℝ
  dd : ℝ → ℝ
  first : ∀ x, HasDerivAt f (d x) x
  second : ∀ x, HasDerivAt d (dd x) x
  continuous : Continuous dd

theorem Test.cont (T : Test) : Continuous T.f :=
  continuous_iff_continuousAt.mpr fun x => (T.first x).continuousAt

def Test.flip (T : Test) : Test where
  f x := T.f (-x)
  d x := -T.d (-x)
  dd x := T.dd (-x)
  first x := by
    simpa [Function.comp_def] using (T.first (-x)).comp x (hasDerivAt_id' x).neg
  second x := by
    have h := ((T.second (-x)).comp x (hasDerivAt_id' x).neg).neg
    simp [Function.comp_def] at h
    exact h
  continuous := T.continuous.comp continuous_id.neg

def Test.square : Test where
  f x := x^2
  d x := 2*x
  dd _ := 2
  first x := by
    have h := (hasDerivAt_id' x).pow 2
    simp at h
    exact h
  second x := by simpa using (hasDerivAt_id' x).const_mul 2
  continuous := continuous_const

def Test.linear : Test where
  f x := x
  d _ := 1
  dd _ := 0
  first := hasDerivAt_id'
  second x := hasDerivAt_const x _
  continuous := continuous_const

def Evolves (P : Path) (r u v : ℝ) : Prop :=
  ∀ T : Test, ∀ t ∈ Icc u v,
    (P.state t).eval T.f - (P.state u).eval T.f =
      r/2 * ∫ s in Ioc u t, (P.rate s).eval T.dd

def Law.moment (M : Law) := M.eval (fun x => x^2)
def Law.remaining (M : Law) := 1-M.moment

variable {P : Path} {r u v : ℝ}

theorem Evolves.moment (H : Evolves P r u v) {t : ℝ} (ht : t ∈ Icc u v) :
    (P.state t).moment = (P.state u).moment + r*(t-u) := by
  have h := H Test.square t ht
  simp only [Test.square,Law.const,setIntegral_const,Real.volume_real_Ioc,
    max_eq_left (sub_nonneg.mpr ht.1),smul_eq_mul] at h
  unfold Law.moment
  linarith

theorem Evolves.mean (H : Evolves P r u v) {t : ℝ} (ht : t ∈ Icc u v) :
    (P.state t).eval id = (P.state u).eval id := by
  have h := H Test.linear t ht
  simp only [Test.linear,Law.const,integral_zero,mul_zero,sub_eq_zero] at h
  exact h

def Control (P : Path) : Prop := Evolves P (P.state 0).remaining 0 1

theorem Control.remaining (H : Control P) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (P.state t).remaining = (P.state 0).remaining*(1-t) := by
  have hm := Evolves.moment H ht
  rw [Law.remaining,hm]
  unfold Law.remaining
  ring
end RegularCapacity.Columns
end
