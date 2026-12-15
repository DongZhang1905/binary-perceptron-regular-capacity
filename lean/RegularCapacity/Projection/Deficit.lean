import RegularCapacity.Projection.Coupling
import RegularCapacity.Endpoint.Wrapping

/-!
# Conditional projection decreases the expected deficit

The test for the negative half-line is an actual L² indicator. Its
pullback along the observation map is still between zero and one.
This gives the bound on the projected correction directly by adjunction.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Projection

open MeasureTheory Filter Topology

open scoped InnerProductSpace
open Endpoint

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
variable {μ : Measure Ω} {ν : Measure Ξ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

def deficit (Y : Lp ℝ 2 μ) := ∫ ω, negative (Y ω) ∂μ

def UnitTest (ξ : Lp ℝ 2 μ) := ∀ᵐ ω ∂μ, ξ ω ∈ Set.Icc (0:ℝ) 1

omit [IsFiniteMeasure μ] in
theorem deficit_nonneg (Y : Lp ℝ 2 μ) : 0 ≤ deficit Y :=
  integral_nonneg (fun _ => le_max_left _ _)

theorem deficit_bound (Y : Lp ℝ 2 μ) {ξ : Lp ℝ 2 μ} (h : UnitTest ξ) :
    -⟪Y,ξ⟫_ℝ ≤ deficit Y := by
  rw [L2.inner_def,← integral_neg,deficit]
  apply integral_mono_ae (L2.integrable_inner (𝕜 := ℝ) Y ξ).neg
    (negative_integrable ((Lp.memLp Y).integrable (by norm_num)))
  filter_upwards [h] with ω hω
  simp only [Pi.neg_apply,Real.inner_apply,negative]
  rcases le_total 0 (Y ω) with hp|hp
  · exact le_trans (neg_nonpos.mpr (mul_nonneg hp hω.1)) (le_max_left _ _)
  · have he := mul_le_mul_of_nonpos_left hω.2 hp
    apply le_trans _ (le_max_right _ _)
    linarith

theorem deficit_attained (Y : Lp ℝ 2 μ) :
    ∃ ξ : Lp ℝ 2 μ, UnitTest ξ ∧ -⟪Y,ξ⟫_ℝ = deficit Y := by
  let S := {ω | Y ω < 0}
  have hs : MeasurableSet S := measurableSet_lt (Lp.stronglyMeasurable Y).measurable measurable_const
  let ξ := indicatorConstLp 2 hs (measure_ne_top μ S) (1:ℝ)
  have ht : ξ =ᵐ[μ] S.indicator (fun _ => (1:ℝ)) := indicatorConstLp_coeFn
  refine ⟨ξ,?_,?_⟩
  · filter_upwards [ht] with ω hω
    rw [hω]
    by_cases h : ω ∈ S <;> simp [h]
  rw [L2.inner_def,← integral_neg,deficit]
  apply integral_congr_ae
  filter_upwards [ht] with ω hω
  rw [Real.inner_apply,hω,negative]
  rcases lt_or_ge (Y ω) 0 with h|h
  · rw [Set.indicator_of_mem (show ω ∈ S from h),mul_one,max_eq_right (by linarith)]
  · rw [Set.indicator_of_notMem (show ω ∉ S from not_lt.mpr h),mul_zero,neg_zero,
      max_eq_left (neg_nonpos.mpr h)]

theorem deficit_zero {Y : Lp ℝ 2 μ} (h : deficit Y = 0) : ∀ᵐ ω ∂μ, 0 ≤ Y ω := by
  have he := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun _ => le_max_left _ _)
    (negative_integrable ((Lp.memLp Y).integrable (by norm_num)))).mp h
  filter_upwards [he] with ω hω
  change max 0 (-Y ω) = 0 at hω
  exact neg_nonpos.mp ((le_max_right _ _).trans_eq hω)

def observation {f : Ξ → Ω} (hf : MeasurePreserving f ν μ) : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 ν :=
  Lp.compMeasurePreservingₗᵢ ℝ f hf

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
theorem observation_test {f : Ξ → Ω} (hf : MeasurePreserving f ν μ)
    {ξ : Lp ℝ 2 μ} (h : UnitTest ξ) : UnitTest (observation hf ξ) := by
  have he : ⇑(observation hf ξ) =ᵐ[ν] ξ ∘ f := Lp.coeFn_compMeasurePreserving ξ hf
  filter_upwards [he,hf.quasiMeasurePreserving.ae h] with x hx hx'
  rw [hx]; exact hx'

theorem correction_deficit {f : Ξ → Ω} (hf : MeasurePreserving f ν μ)
    (Y : Lp ℝ 2 ν) (Z : Lp ℝ 2 μ) :
    deficit (Z + correction (observation hf) Y Z) ≤ deficit Y := by
  obtain ⟨ξ,hξ,he⟩ := deficit_attained (Z + correction (observation hf) Y Z)
  rw [← he,inner_add_left,correction_inner,add_sub_cancel]
  exact deficit_bound Y (observation_test hf hξ)

theorem shift_deficit (Y U : Lp ℝ 2 μ) :
    deficit (Y-U) ≤ deficit Y + ∫ ω, |U ω| ∂μ := by
  have h₁ := (Lp.memLp Y).integrable (by norm_num)
  have h₂ := (Lp.memLp U).integrable (by norm_num)
  rw [deficit,deficit,← integral_add (negative_integrable h₁) h₂.abs]
  apply integral_mono_ae (negative_integrable ((Lp.memLp (Y-U)).integrable (by norm_num)))
    ((negative_integrable h₁).add h₂.abs)
  filter_upwards [Lp.coeFn_sub Y U] with ω hω
  simp only [Pi.add_apply,hω,Pi.sub_apply,negative]
  exact max_le (add_nonneg (le_max_left _ _) (abs_nonneg _))
    (by linarith [le_max_right 0 (-Y ω),le_abs_self (U ω)])

end RegularCapacity.Projection
end
