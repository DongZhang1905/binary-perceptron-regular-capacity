import RegularCapacity.Gordon.Reflection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# An interpolation with a fixed row under reflection
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Gordon

open MeasureTheory Filter Topology Set
open ProbabilityTheory
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {I J : Type*} {P A : I → J → E} {b : I → J → ℝ} {t : ℝ}

structure Ordered (P A : I → J → E) : Prop where
  orth : ∀ i j k l, ⟪P i j,A k l⟫ = 0
  cross : ∀ i j k l, ⟪A i j,A k l⟫ ≤ ⟪P i j,P k l⟫
  same : ∀ i j l, ⟪A i j,A i l⟫ = ⟪P i j,P i l⟫

def mix (p a : E) (t : ℝ) := Real.sin t • p + Real.cos t • a
def velocity (p a : E) (t : ℝ) := Real.cos t • p - Real.sin t • a
def array (P A : I → J → E) (b : I → J → ℝ) (t : ℝ) (z : E) (i : I) (j : J) :=
  ⟪mix (P i j) (A i j) t,z⟫ + b i j

theorem array_deriv (z : E) (i : I) (j : J) :
    HasDerivAt (fun r => array P A b r z i j) ⟪velocity (P i j) (A i j) t,z⟫ t := by
  simpa only [array,mix,velocity,inner_add_left,inner_sub_left,real_inner_smul_left,neg_mul,
    inner_neg_left,Pi.add_apply,sub_eq_add_neg] using ((((Real.hasDerivAt_sin t).mul_const ⟪P i j,z⟫).add
      ((Real.hasDerivAt_cos t).mul_const ⟪A i j,z⟫)).add_const (b i j))

theorem array_cont (P A : I → J → E) (b : I → J → ℝ) (t : ℝ) :
    Continuous (array P A b t) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact (continuous_const.inner continuous_id).add continuous_const

theorem velocity_le (p a : E) (t : ℝ) : ‖velocity p a t‖ ≤ ‖p‖ + ‖a‖ := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg p) (Real.abs_cos_le_one _))
    (mul_le_of_le_one_left (norm_nonneg a) (Real.abs_sin_le_one _))

theorem Ordered.inner_eq (h : Ordered P A) (i : I) (j : J) (k : I) (l : J) :
    ⟪mix (P k l) (A k l) t,velocity (P i j) (A i j) t⟫ =
      Real.sin t * Real.cos t * (⟪P k l,P i j⟫ - ⟪A k l,A i j⟫) := by
  have ha : ⟪A k l,P i j⟫ = 0 := by rw [real_inner_comm,h.orth]
  simp only [mix,velocity,inner_add_left,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right,h.orth,ha]
  ring

theorem Ordered.fixed (h : Ordered P A) (i : I) (j : J) (z : E) :
    array P A b t (flip (velocity (P i j) (A i j) t) z) i = array P A b t z i := by
  funext l
  simp only [array,flip_eval,h.inner_eq,h.same,sub_self,mul_zero,sub_zero]

theorem Ordered.less (h : Ordered P A) (ht : t ∈ Icc (0:ℝ) (Real.pi/2))
    (i : I) (j : J) (z : E) (hz : 0 ≤ ⟪velocity (P i j) (A i j) t,z⟫) (k : I) (l : J) :
    array P A b t (flip (velocity (P i j) (A i j) t) z) k l ≤ array P A b t z k l := by
  have hs := Real.sin_nonneg_of_mem_Icc ⟨ht.1,ht.2.trans (half_le_self Real.pi_pos.le)⟩
  have hc := Real.cos_nonneg_of_mem_Icc ⟨(neg_nonpos.mpr Real.pi_div_two_pos.le).trans ht.1,ht.2⟩
  rw [array,array,flip_eval,h.inner_eq]
  exact add_le_add_left (sub_le_self _ (mul_nonneg (by positivity)
    (mul_nonneg (mul_nonneg hs hc) (sub_nonneg.mpr (h.cross k l i j))))) _

end RegularCapacity.Gordon
end
