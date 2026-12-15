import RegularCapacity.GaussianDual.Inverse
import RegularCapacity.Columns.Equation

/-!
# The Legendre transform supplies an admissible spatial test
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianDual

open MeasureTheory Filter Topology Set
open Heat (conv k kx kxx)
open scoped Real
variable {t x y z r a b d : ℝ}
namespace Datum
variable (D : Datum)

def value (t x : ℝ) := x*D.arg t x-D.cost t (D.arg t x)

theorem optimum (ht : 0 < t) (x z : ℝ) : x*z-D.cost t z ≤ D.value t x := by
  unfold value
  have hc : Continuous (D.cost t) := continuous_iff_continuousAt.2
    fun y => (D.derivative ht y).continuousAt
  have h := D.solved ht x
  rcases lt_trichotomy z (D.arg t x) with hz|hz|hz
  · obtain ⟨c,hc',hd⟩ := exists_hasDerivAt_eq_slope (D.cost t) (D.grad t) hz hc.continuousOn
      (fun c _ => D.derivative ht c)
    have h₁ := ((D.increasing ht hc'.2).trans_eq h).le
    rw [hd,div_le_iff₀ (sub_pos.mpr hz)] at h₁
    linarith
  · rw [hz]
  obtain ⟨c,hc',hd⟩ := exists_hasDerivAt_eq_slope (D.cost t) (D.grad t) hz hc.continuousOn
    (fun c _ => D.derivative ht c)
  have h₁ := (h.symm.trans_lt (D.increasing ht hc'.1)).le
  rw [hd,le_div_iff₀ (sub_pos.mpr hz)] at h₁
  linarith

theorem value_dx (ht : 0 < t) (x : ℝ) : HasDerivAt (D.value t) (D.arg t x) x := by
  have h := ((hasDerivAt_id' x).mul (D.arg_dx ht x)).sub
    ((D.derivative ht _).comp x (D.arg_dx ht x))
  rw [D.solved ht,one_mul,add_sub_cancel_right] at h
  exact h

def test (ht : 0 < t) : Columns.Test where
  f := D.value t
  d := D.arg t
  dd x := (D.weight t x)⁻¹
  first := D.value_dx ht
  second := D.arg_dx ht
  continuous := (D.weight_cont ht).inv₀ fun x => (D.positive ht (D.arg t x)).ne'

theorem cost_at (ht : 0 < t) (z : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => D.cost p.1 p.2) (t,z) :=
  (Heat.continuous Heat.heat0 (Heat.of_lipschitz D.lip) ht z).add
    (continuousAt_const.mul ((continuous_snd.continuousAt.pow 2).add continuous_fst.continuousAt))

theorem value_at (ht : 0 < t) (x : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => D.value p.1 p.2) (t,x) :=
  (continuous_snd.continuousAt.mul (D.arg_at ht x)).sub ((D.cost_at ht (D.arg t x)).comp
    (x := (t,x)) (f := fun p : ℝ × ℝ => (p.1,D.arg p.1 p.2))
    (continuous_fst.continuousAt.prodMk_nhds (D.arg_at ht x)))


end Datum

end RegularCapacity.GaussianDual
end
