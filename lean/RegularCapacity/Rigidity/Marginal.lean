import RegularCapacity.Rigidity.Density

/-!
# Identifying pushforward laws by bounded tests
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Rigidity

open MeasureTheory Filter Topology Set
open Columns Flow Connector
open Smoothing (normal)
open scoped Real
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X G Y W : Ω → ℝ} {M N : Law} {F : Signal}

theorem identify {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν]
    {Z : Ω → α} (hm : Measurable Z)
    (ht : ∀ p : α → ℝ, Measurable p → (∀ z, ‖p z‖ ≤ 1) →
      (∫ ω, p (Z ω) ∂μ) = ∫ z, p z ∂ν) : MeasurePreserving Z μ ν := by
  refine ⟨hm,?_⟩
  ext S hs
  let p := S.indicator (fun _ => (1:ℝ))
  have hp : Measurable p := measurable_const.indicator hs
  have hn (z) : ‖p z‖ ≤ 1 := by
    by_cases hz : z ∈ S <;> simp [p,hz]
  have he := ht p hp hn
  rw [← integral_map hm.aemeasurable hp.aestronglyMeasurable] at he
  unfold p at he
  rw [integral_indicator hs,integral_indicator hs,setIntegral_const,setIntegral_const,
    smul_eq_mul,smul_eq_mul,mul_one,mul_one] at he
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp he

theorem original (h : Bounded μ W) : MeasurePreserving Prod.fst (bias μ W) μ := by
  have := probability h
  refine identify measurable_fst (fun p hm hb => ?_)
  rw [change h ((integ hm hb).comp_fst normal),integral_fun_fst,probReal_univ,one_smul]
  have he : (fun z : Ω × ℝ => perturb W z * p z.1) = fun z => (W z.1*p z.1)*cap z.2 := by
    ext z; unfold perturb; ring
  rw [he,integral_prod_mul (fun ω => W ω*p ω) cap,zero,mul_zero,add_zero]

end RegularCapacity.Rigidity
end
