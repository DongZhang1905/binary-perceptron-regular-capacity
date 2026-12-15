import RegularCapacity.Polarization.Product

/-!
# Quadratic estimates after integrating out an auxiliary observation
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Polarization

open MeasureTheory Filter Topology Set
open Bridge
variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
variable {α : Measure S} {β : Measure T} [IsProbabilityMeasure α] [IsProbabilityMeasure β]
variable {u v : S × T → ℝ}

theorem jensen {g : T → ℝ} (hi : Integrable g β) (hh : Integrable (fun z => g z ^ 2) β) :
    (∫ z, g z ∂β)^2 ≤ ∫ z, g z^2 ∂β := by
  let a := ∫ z, g z ∂β
  have h : ∫ z, 2*a*g z - a^2 ∂β ≤ ∫ z, g z^2 ∂β :=
    integral_mono ((hi.const_mul _).sub (integrable_const _)) hh
      fun z => by change 2*a*g z-a^2 ≤ g z^2; nlinarith [sq_nonneg (a-g z)]
  rw [integral_sub (hi.const_mul _) (integrable_const _),integral_const_mul,integral_const,
    probReal_univ,one_smul] at h
  change 2*a*a-a^2 ≤ _ at h
  change a^2 ≤ _
  linarith

theorem mean_sq (hu : MemLp u 2 (α.prod β)) :
    ∀ᵐ x ∂α, marginal β u x ^ 2 ≤ ∫ z, u (x,z)^2 ∂β := by
  filter_upwards [(hu.integrable (by norm_num : (1:ENNReal) ≤ 2)).prod_right_ae,
    hu.integrable_sq.prod_right_ae] with x hi hh
  exact jensen hi hh

theorem mean_mem (hu : MemLp u 2 (α.prod β)) : MemLp (marginal β u) 2 α := by
  have hm : AEStronglyMeasurable (marginal β u) α :=
    (hu.integrable (by norm_num : (1:ENNReal) ≤ 2)).integral_prod_left.aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq hm).2
  exact hu.integrable_sq.integral_prod_left.mono_nonneg (hm.aemeasurable.pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun _ => sq_nonneg _) (mean_sq hu)

theorem mean_bound (hu : MemLp u 2 (α.prod β)) :
    ∫ x, marginal β u x ^ 2 ∂α ≤ ∫ w, u w ^ 2 ∂α.prod β := by
  rw [integral_prod _ hu.integrable_sq]
  exact integral_mono_ae (mean_mem hu).integrable_sq hu.integrable_sq.integral_prod_left (mean_sq hu)

theorem mean_distance (hu : MemLp u 2 (α.prod β)) (hv : MemLp v 2 (α.prod β)) :
    ∫ x, (marginal β u x - marginal β v x)^2 ∂α ≤ ∫ w, (u w-v w)^2 ∂α.prod β := by
  refine le_trans (le_of_eq (integral_congr_ae ?_)) (mean_bound (hu.sub hv))
  have hi : (1:ENNReal) ≤ 2 := by norm_num
  filter_upwards [(hu.integrable hi).prod_right_ae,(hv.integrable hi).prod_right_ae] with x h₁ h₂
  simp only [marginal,integral_sub h₁ h₂]

end RegularCapacity.Polarization
end
