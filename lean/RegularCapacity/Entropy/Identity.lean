import RegularCapacity.Entropy.Curvature

/-!
# An exact nonsingular identity for the rate measures
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Entropy

open MeasureTheory Filter Topology Set
open Columns Projection
variable {a r t x : ℝ} {P : Columns.Path}

theorem on_interval (hp : Full P) (hr : r ∈ Icc (0:ℝ) 1) (T : Test) :
    (P.state 1).eval T.f - (P.state r).eval T.f =
      1/2 * ∫ s in Ioc r 1, (P.rate s).eval T.dd := by
  have h := (full_iff.mp hp).1 T
  have hh := h 1 ⟨zero_le_one,le_rfl⟩
  have he := setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    (P.rate_integrable T.continuous 0 r) (P.rate_integrable T.continuous r 1)
  rw [Ioc_union_Ioc_eq_Ioc hr.1 hr.2] at he
  rw [he] at hh
  linarith only [hh,h r hr]

theorem shape_even (a x : ℝ) : shape a (-x) = shape a x := by
  have he : state a (-x) = 1-state a x := by unfold state; ring
  rw [shape,he,Real.binEntropy_one_sub,shape]

theorem terminal_value (hp : Full P) (a : ℝ) :
    (P.state 1).eval (shape a) = shape a 1 := by
  refine (integral_congr_ae ?_).trans ((P.state 1).const (shape a 1))
  filter_upwards [hp.1.terminal] with x hx
  rcases hx with rfl|rfl
  · rfl
  · exact shape_even _ _

theorem identity (hp : Full P) (ha : 1 < a) (hr : r ∈ Icc (0:ℝ) 1) :
    (∫ s in Ioc r 1, (P.rate s).eval (weight a)) =
      (P.state r).eval (shape a) - shape a 1 := by
  have he := on_interval hp hr
    (extend (shape a 0) (slopeAt a 0) (curvature a) (cont_curvature ha))
  have hf := fun M => eval_extension M (cont_curvature ha) (shape_deriv ha) (slope_deriv ha)
  have hg (M : Law) : M.eval (curvature a) = -2*M.eval (weight a) :=
    integral_const_mul _ _
  rw [hf,hf,terminal_value hp] at he
  simp only [extend,hg,integral_const_mul] at he
  linarith only [he]

end RegularCapacity.Entropy
end
