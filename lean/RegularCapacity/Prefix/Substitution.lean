import RegularCapacity.Prefix.Inverse
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Change of variables without a derivative assumption at either endpoint
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Prefix

open MeasureTheory Filter Topology Set
open Smoothing Start Split Columns
open scoped Real
variable {a b Q s t v : ℝ} {f U p : ℝ → ℝ}
variable (h : Data a Q f U)
variable (ha : 0 < a)

theorem substitution (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) (g : ℝ → ℝ)
    (hi : IntegrableOn g (Ioc (clock f s) (clock f t))) :
    IntegrableOn (fun x => speed h x * g (clock f x)) (Ioc s t) ∧
    (∫ x in Ioc s t, speed h x * g (clock f x)) =
      ∫ y in Ioc (clock f s) (clock f t), g y := by
  have hd : ∀ x ∈ Ioo s t, HasDerivAt (clock f) (speed h x) x :=
    fun _ hx => clock_derivative h ⟨hs.trans_lt hx.1,hx.2.trans_le ht⟩
  have hn : ∀ x ∈ Ioo s t, 0 ≤ speed h x := fun x _ => speed_nonneg h x
  have he := integral_Icc_deriv_smul_of_deriv_nonneg (g := g)
    (clock_cont h).continuousOn hd hn hst
  have hi' := (integrableOn_Icc_deriv_smul_iff_of_deriv_nonneg (g := g)
    (clock_cont h).continuousOn hd hn hst).mpr ((integrableOn_Icc_iff_integrableOn_Ioc (by finiteness)).mpr hi)
  rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc] at he
  exact ⟨hi'.mono_set Ioc_subset_Icc_self,he⟩

theorem evolution (T : Test) (hs : s ∈ Icc (0:ℝ) 1) :
    ((raw h).state s).eval T.f - ((raw h).state 0).eval T.f =
      1/2 * ∫ y in Ioc (clock f 0) (clock f s), ((path h ha).rate y).eval T.dd := by
  let g := fun y => ((path h ha).rate y).eval T.dd
  obtain ⟨hi,he⟩ := substitution h le_rfl hs.1 hs.2 g
    ((path h ha).rate_integrable T.continuous _ _)
  have hd : ∀ x ∈ Ioo 0 s, HasDerivAt (fun r => ((raw h).state r).eval T.f)
      (speed h x * g (clock f x) / 2) x := by
    intro x hx
    have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨hx.1,hx.2.trans_le hs.2⟩
    unfold g
    rw [path_rate h ha (Ioo_subset_Icc_self hx')]
    exact raw_derivative h T hx'
  have hu := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
    ((raw h).continuous _ T.cont).continuousOn hd
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1).mpr (hi.div_const 2))
  rw [intervalIntegral.integral_of_le hs.1,integral_div,he] at hu
  rw [← hu,one_div,div_eq_inv_mul]

theorem evolves : Evolves (path h ha) 1 0 Q := by
  intro T t ht
  obtain ⟨s,hs,rfl⟩ := reached h ha ht
  have hz : (path h ha).state 0 = (raw h).state 0 := by
    simpa only [clock_zero h] using path_state h ha (left_mem_Icc.mpr zero_le_one)
  rw [path_state h ha hs,hz]
  simpa only [clock_zero h] using evolution h ha T hs

end RegularCapacity.Prefix
end
