import RegularCapacity.Static.Existence

/-!
# Passing from continuous multipliers to all measurable events
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Static

open MeasureTheory Filter Topology Set
open Columns
open Smoothing (normal)
variable {M N : Columns.Law} {a b t : ℝ}

open Spectral

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {X H : Ω → ℝ}

theorem closed_test (hm : Measurable X) (hi : Integrable H ρ)
    (h : ∀ g : ℝ → ℝ, Continuous g → (∫ ω, H ω*g (X ω) ∂ρ) = 0)
    {S : Set ℝ} (hs : IsClosed S) : (∫ ω in X ⁻¹' S, H ω ∂ρ) = 0 := by
  let g := fun n x => (thickenedIndicator (accuracy_pos n) S x : ℝ)
  have hc (n) : Continuous (g n) := NNReal.continuous_coe.comp
    (thickenedIndicator (accuracy_pos n) S).continuous
  have h₁ : Tendsto (fun n => ∫ ω, H ω*g n (X ω) ∂ρ) atTop
      (𝓝 (∫ ω, (X ⁻¹' S).indicator H ω ∂ρ)) := by
    refine tendsto_integral_of_dominated_convergence _ ?_ hi.norm ?_ ?_
    · exact fun n => hi.aestronglyMeasurable.mul ((hc n).measurable.comp hm).aestronglyMeasurable
    · intro n
      refine Eventually.of_forall fun ω => ?_
      rw [norm_mul,Real.norm_eq_abs (g _ _),abs_of_nonneg (NNReal.coe_nonneg _)]
      exact mul_le_of_le_one_right (norm_nonneg _) (thickenedIndicator_le_one (accuracy_pos n) S _)
    apply Eventually.of_forall
    intro ω
    have ht := tendsto_pi_nhds.1 (thickenedIndicator_tendsto_indicator_closure
      accuracy_pos accuracy_zero S) (X ω)
    rw [hs.closure_eq] at ht
    have ht' := (NNReal.continuous_coe.tendsto _).comp ht
    have hh := ht'.const_mul (H ω)
    by_cases hw : X ω ∈ S
    · simpa [g,Function.comp_def,hw,Set.indicator_of_mem] using hh
    simpa [g,Function.comp_def,hw,Set.indicator_of_notMem] using hh
  rw [integral_indicator (hm hs.measurableSet)] at h₁
  exact tendsto_nhds_unique h₁ (tendsto_const_nhds.congr fun n => (h _ (hc n)).symm)

theorem measurable_test (hm : Measurable X) (hi : Integrable H ρ)
    (h : ∀ g : ℝ → ℝ, Continuous g → (∫ ω, H ω*g (X ω) ∂ρ) = 0)
    {S : Set ℝ} (hs : MeasurableSet S) : (∫ ω in X ⁻¹' S, H ω ∂ρ) = 0 := by
  induction S, hs using MeasurableSpace.induction_on_inter
    (borel_eq_generateFrom_isClosed (α := ℝ)) isPiSystem_isClosed with
  | empty => simp
  | basic s hs => exact closed_test hm hi h hs
  | compl s hs ih =>
    have he : (∫ ω, H ω ∂ρ) = 0 := by simpa using h (fun _ => 1) continuous_const
    rw [preimage_compl]
    have ha := integral_add_compl (hm hs) hi
    rwa [he,ih,zero_add] at ha
  | iUnion f hd hf ih =>
    rw [preimage_iUnion,integral_iUnion (fun i => hm (hf i))
      (fun i j hij => (hd hij).preimage X) hi.integrableOn]
    simp [ih]

end RegularCapacity.Static
end
