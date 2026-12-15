import RegularCapacity.Endpoint.Wrapping

/-!
# Vanishing endpoint deficit for a sequence of lifts
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Endpoint

open Spectral

open MeasureTheory ProbabilityTheory Filter Topology

theorem wrapped_start {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {Z : Ω → ℝ} {Y : Ξ → ℝ} {D : ℝ} (hD : 0 < D) (hZ : MemLp Z 2 μ)
    (hl : IdentDistrib Y (fun ω => wrap D (Z ω)) ν μ) :
    (∫ ξ, |Y ξ| ∂ν) ≤ √(∫ ω, Z ω^2 ∂μ) := by
  have hw : Integrable (fun ω => |wrap D (Z ω)|) μ := by
    have hi := (hZ.integrable (by norm_num)).abs
    apply hi.mono' (continuous_abs.measurable.comp_aemeasurable hl.aemeasurable_snd).aestronglyMeasurable
    exact Eventually.of_forall fun ω => by simpa using wrap_abs hD (Z ω)
  have he := (hl.comp continuous_abs.measurable).integral_eq
  apply le_trans he.le
  exact le_trans (integral_mono hw (hZ.integrable (by norm_num)).abs
    (fun ω => wrap_abs hD (Z ω))) (mean_abs_le hZ)

theorem lifted_limit {Ω Ξ : ℕ → Type*} [∀ i, MeasurableSpace (Ω i)]
    [∀ i, MeasurableSpace (Ξ i)] {μ : ∀ i, Measure (Ω i)} {ν : ∀ i, Measure (Ξ i)}
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    {X Z : ∀ i, Ω i → ℝ} {Y U : ∀ i, Ξ i → ℝ} {D : ℕ → ℝ} {C : ℝ}
    (hD : Tendsto D atTop atTop)
    (hX : ∀ i, MemLp (X i) 2 (μ i)) (hY : ∀ i, MemLp (Y i) 2 (ν i))
    (hZ : ∀ i, MemLp (Z i) 2 (μ i))
    (hp : ∀ i, 0 ≤ᵐ[μ i] X i)
    (hs : ∀ i, IdentDistrib (U i) (fun ω => wrap (D i) (Z i ω)) (ν i) (μ i))
    (hl : ∀ i, IdentDistrib (fun ξ => wrap (D i) (Y i ξ))
      (fun ω => wrap (D i) (X i ω + Z i ω)) (ν i) (μ i))
    (hb : ∀ᶠ i in atTop, (∫ ξ, Y i ξ^2 ∂ν i)+2*(∫ ω, X i ω^2 ∂μ i) ≤ C)
    (hz : Tendsto (fun i => ∫ ω, Z i ω^2 ∂μ i) atTop (𝓝 0)) :
    Tendsto (fun i => (∫ ξ, negative (Y i ξ) ∂ν i) + (∫ ξ, |U i ξ| ∂ν i))
      atTop (𝓝 0) := by
  have hr := hz.sqrt
  rw [Real.sqrt_zero] at hr
  have hc := ((hz.const_mul 2).const_add C).div_atTop hD
  have ht := (hr.add hc).add hr
  simp only [zero_add] at ht
  apply squeeze_zero' (Eventually.of_forall fun _ =>
    add_nonneg (integral_nonneg fun _ => le_max_left _ _)
      (integral_nonneg fun _ => abs_nonneg _)) _ ht
  filter_upwards [hD.eventually (eventually_gt_atTop 0),hb] with i hi hi'
  exact add_le_add ((lifted_deficit hi (hX i) (hZ i) (hY i) (hp i) (hl i)).trans
    (add_le_add le_rfl (div_le_div_of_nonneg_right (add_le_add hi' le_rfl) hi.le)))
    (wrapped_start hi (hZ i) (hs i))

end RegularCapacity.Endpoint
end
