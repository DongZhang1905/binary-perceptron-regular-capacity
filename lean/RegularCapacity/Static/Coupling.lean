import RegularCapacity.Static.Indicators

/-!
# An endpoint martingale coupling with independent standard normal input
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Static

open MeasureTheory Filter Topology Set
open Columns
open Smoothing (normal)
variable {M N : Columns.Law} {a b t : ℝ}

theorem output {q : Plan M} (h : Output N q) : MeasurePreserving Prod.snd (μ q) N.μ := by
  refine ⟨measurable_snd,ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_⟩
  rw [integral_map measurable_snd.aemeasurable f.continuous.measurable.aestronglyMeasurable]
  exact h f f.continuous

abbrev start (p : Triple) := p.1.1
abbrev info := MeasurableSpace.comap start inferInstance

theorem martingale {q : Plan M} (h : Martingale q) :
    start =ᵐ[μ q] (μ q)[Prod.snd | info] := by
  have hm : Measurable start := measurable_fst.fst
  have hi : Integrable start (μ q) := xy_integrable q continuous_fst
  have hj : Integrable Prod.snd (μ q) := xy_integrable q continuous_snd
  have hg : Measurable[info] start := measurable_iff_comap_le.mpr le_rfl
  refine ae_eq_condExp_of_forall_setIntegral_eq hm.comap_le hj (fun _ _ _ => hi.integrableOn)
    ?_ hg.stronglyMeasurable.aestronglyMeasurable
  rintro _ ⟨S,hs,rfl⟩ _
  have he := measurable_test hm (hj.sub hi) h hs
  rw [integral_sub' hj.integrableOn hi.integrableOn,sub_eq_zero] at he
  exact he.symm

theorem coupling {P : Columns.Path} (hp : Full P) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ ρ : Measure Triple, IsProbabilityMeasure ρ ∧
      ρ.map Prod.fst = (P.state a).μ.prod normal ∧ ρ.map Prod.snd = (P.state b).μ ∧
      ρ[Prod.snd | info] =ᵐ[ρ] start ∧ Retiming.mass P a b ≤ ∫ p, p.1.2*p.2 ∂ρ := by
  obtain ⟨q,hy,hm,hc⟩ := exists_plan hp ha hab hb
  exact ⟨μ q,inferInstance,(first q).map_eq,(output hy).map_eq,(martingale hm).symm,hc⟩

end RegularCapacity.Static
end
