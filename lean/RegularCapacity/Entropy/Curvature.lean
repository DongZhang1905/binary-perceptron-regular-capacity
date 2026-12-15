import RegularCapacity.Entropy.Extension
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# Binary entropy at a radius strictly larger than one
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Entropy

open MeasureTheory Filter Topology Set
open Columns Projection
variable {a r t x : ℝ} {P : Columns.Path}

def state (a x : ℝ) := (1+x/a)/2
def shape (a x : ℝ) := 2*Real.binEntropy (state a x)
def slopeAt (a x : ℝ) := (Real.log (1-state a x)-Real.log (state a x))/a
def weight (a x : ℝ) := (a^2-min (x^2) 1)⁻¹
def curvature (a x : ℝ) := -2*weight a x

theorem span (ha : 1 < a) : 1 < a^2 := by nlinarith

theorem weight_pos (ha : 1 < a) (x : ℝ) : 0 < weight a x :=
  inv_pos.mpr (sub_pos.mpr ((min_le_right _ _).trans_lt (span ha)))

theorem cont_weight (ha : 1 < a) : Continuous (weight a) :=
  (continuous_const.sub ((continuous_id.pow 2).min continuous_const)).inv₀ fun x =>
    (sub_pos.mpr ((min_le_right (x^2) _).trans_lt (span ha))).ne'

theorem cont_curvature (ha : 1 < a) : Continuous (curvature a) :=
  continuous_const.mul (cont_weight ha)

theorem cont_shape (a : ℝ) : Continuous (shape a) :=
  continuous_const.mul (Real.binEntropy_continuous.comp
    ((continuous_const.add (continuous_id.div_const _)).div_const _))

theorem state_range (ha : 1 < a) (hx : x ∈ Icc (-1:ℝ) 1) : state a x ∈ Ioo 0 1 := by
  have hp : 0 < a := by linarith
  have hl : -1 < x/a := (lt_div_iff₀ hp).2 (by linarith [hx.1])
  have hh : x/a < 1 := (div_lt_iff₀ hp).2 (by linarith [hx.2])
  unfold state
  constructor <;> linarith

theorem state_deriv (a x : ℝ) : HasDerivAt (state a) ((1/a)/2) x :=
  (((hasDerivAt_id' x).div_const a).const_add 1).div_const 2

theorem shape_deriv (ha : 1 < a) (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) :
    HasDerivAt (shape a) (slopeAt a x) x := by
  have hp := state_range ha hx
  have h := ((Real.hasDerivAt_binEntropy hp.1.ne' hp.2.ne).comp x
    (state_deriv a x)).const_mul 2
  convert h using 1
  · rfl
  unfold slopeAt
  ring

theorem slope_deriv (ha : 1 < a) (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) :
    HasDerivAt (slopeAt a) (curvature a x) x := by
  have hp := state_range ha hx
  have h₀ := (sub_pos.mpr hp.2).ne'
  have h₁ := hp.1.ne'
  have h₂ : 0 < a := by linarith
  have h₃ : x^2 ≤ 1 := by nlinarith [hx.1,hx.2]
  have h₄ : 0 < a^2-x^2 := by linarith [span ha]
  have h := ((((state_deriv a x).const_sub 1).log h₀).sub
    ((state_deriv a x).log h₁)).div_const a
  convert h using 1
  · rfl
  unfold curvature weight
  rw [min_eq_left h₃]
  field_simp
  unfold state
  field_simp
  ring

end RegularCapacity.Entropy
end
