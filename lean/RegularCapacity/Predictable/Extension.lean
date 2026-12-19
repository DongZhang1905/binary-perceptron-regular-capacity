import RegularCapacity.Response.Covariance
import Mathlib.MeasureTheory.Measure.MeasuredSets

/-!
# Passing integral inequalities from a generating semiring to all events
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Predictable

open MeasureTheory Filter Topology Set
open scoped InnerProductSpace
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

def test (a : MeasuredSets μ) : Lp ℝ 2 μ := indicatorConstLp 2 a.2 (measure_ne_top _ _) 1

theorem test_cont : Continuous (test (μ := μ)) := by
  apply continuous_iff_continuousAt.2
  intro a
  have h : Tendsto (fun b : MeasuredSets μ => edist b a) (𝓝 a) (𝓝 0) := by
    simpa using ((continuous_id.edist (continuous_const (y := a))).tendsto a)
  exact tendsto_indicatorConstLp_set (s := (a : Set Ω)) (t := fun b : MeasuredSets μ => (b : Set Ω))
    (ht := fun b => b.2) (hs := a.2) (hμs := measure_ne_top _ _) (hμt := fun _ => measure_ne_top _ _)
    (c := (1:ℝ)) (p := 2) (by norm_num) h

theorem integral_test (f : Lp ℝ 2 μ) (a : MeasuredSets μ) :
    ⟪f,test a⟫_ℝ = ∫ ω in (a : Set Ω), f ω ∂μ := by
  have hx : ⇑(test a) =ᵐ[μ] (a : Set Ω).indicator (fun _ => (1:ℝ)) := indicatorConstLp_coeFn
  rw [Response.pairing (D := f) .rfl hx,← integral_indicator (f := ⇑f) (show MeasurableSet (a : Set Ω) from a.2)]
  apply integral_congr_ae
  exact .of_forall fun ω => by by_cases h : ω ∈ (a : Set Ω) <;> simp [h]

theorem integral_cont (f : Lp ℝ 2 μ) :
    Continuous (fun a : MeasuredSets μ => ∫ ω in (a : Set Ω), f ω ∂μ) := by
  simp_rw [← integral_test]
  exact continuous_const.inner test_cont

theorem extend {C : Set (Set Ω)} (hc : IsSetSemiring C)
    (hd : ∃ D : Set (Set Ω), D.Countable ∧ D ⊆ C ∧ μ (⋃₀ D)ᶜ = 0)
    (hg : m = MeasurableSpace.generateFrom C) (f g : Lp ℝ 2 μ)
    (h : ∀ a ∈ C, (∫ ω in a, f ω ∂μ) ≤ ∫ ω in a, g ω ∂μ) :
    ⇑f ≤ᵐ[μ] ⇑g := by
  have hi (u : Lp ℝ 2 μ) := (Lp.memLp u).integrable (by norm_num : (1:ENNReal) ≤ 2)
  have hm (a : Set Ω) (ha : a ∈ C) : MeasurableSet a := by
    exact hg.symm ▸ MeasurableSpace.measurableSet_generateFrom ha
  have hd' := dense_of_generateFrom_isSetSemiring hc hd hg
  apply ae_le_of_forall_setIntegral_le (hi f) (hi g)
  intro a ha _
  refine closure_minimal (t := {z : MeasuredSets μ |
    (∫ ω in (z : Set Ω), f ω ∂μ) ≤ ∫ ω in (z : Set Ω), g ω ∂μ})
    ?_ (isClosed_le (integral_cont f) (integral_cont g)) (hd' ⟨a,ha⟩)
  intro z hz
  obtain ⟨p,hp⟩ := hc.mem_supClosure_iff.mp hz
  have he : ⋃ i ∈ p.parts, i = (z : Set Ω) := by
    simpa only [Finset.sup_id_eq_sSup,sSup_eq_sUnion,sUnion_eq_biUnion,id_eq,
      Finset.mem_coe] using p.sup_parts
  have hk (u : Lp ℝ 2 μ) := integral_biUnion_finset (s := id) p.parts
    (fun i hi' => hm i (hp hi')) p.disjoint (fun _ _ => (hi u).integrableOn)
  simp only [he,id_eq] at hk
  change (∫ ω in (z : Set Ω), f ω ∂μ) ≤ ∫ ω in (z : Set Ω), g ω ∂μ
  rw [hk f,hk g]
  exact Finset.sum_le_sum fun _ hu => h _ (hp hu)

end RegularCapacity.Predictable
end
