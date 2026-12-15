import RegularCapacity.Connector.Taylor

/-!
# An explicit finite rate measure from a pair of bounded random variables
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Connector

open MeasureTheory Filter Topology Set
open Columns Flow
open scoped Real
variable {x y r t s : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {H Y : Ω → ℝ} {M N : Law} {p : ℝ → ℝ}

def unif : Measure ℝ := volume.restrict (Ioc (0:ℝ) 1)

instance : IsProbabilityMeasure unif := by
  constructor
  simp [unif]

structure Bounded (μ : Measure Ω) (H : Ω → ℝ) : Prop where
  measurable : Measurable H
  bound : ∀ᵐ ω ∂μ, ‖H ω‖ ≤ 1

def along (H Y : Ω → ℝ) (z : Ω × ℝ) := point (H z.1) (Y z.1) z.2
def cost (H Y : Ω → ℝ) (z : Ω × ℝ) := weight (H z.1) (Y z.1) z.2

omit [IsProbabilityMeasure μ] in
theorem point_cost (hh : Bounded μ H) (hy : Bounded μ Y) :
    (∀ᵐ z ∂μ.prod unif, ‖along H Y z‖ ≤ 1) ∧
    (∀ᵐ z ∂μ.prod unif, cost H Y z ∈ Icc (0:ℝ) 8) := by
  have he : ∀ᵐ z ∂μ.prod unif, z.2 ∈ Ioc (0:ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
  rw [← eventually_and]
  filter_upwards [he,Measure.quasiMeasurePreserving_fst.ae hh.bound,
    Measure.quasiMeasurePreserving_fst.ae hy.bound] with z hz hx hy
  exact ⟨point_bound hx hy (Ioc_subset_Icc_self hz),weight_range hx hy (Ioc_subset_Icc_self hz)⟩

omit [IsProbabilityMeasure μ] in
theorem measurable (hh : Bounded μ H) (hy : Bounded μ Y) :
    Measurable (along H Y) ∧ Measurable (cost H Y) := by
  have := hh.measurable
  have := hy.measurable
  unfold along cost point weight
  constructor <;> fun_prop

theorem cost_int (hh : Bounded μ H) (hy : Bounded μ Y) :
    Integrable (cost H Y) (μ.prod unif) := by
  refine (integrable_const 8).mono' (measurable hh hy).2.aestronglyMeasurable ?_
  exact (point_cost hh hy).2.mono fun z hz => by
    simpa only [Real.norm_of_nonneg hz.1] using hz.2

theorem integrated (hh : Bounded μ H) (hy : Bounded μ Y) (T : Test) :
    (∫ z, T.dd (along H Y z)*cost H Y z ∂μ.prod unif) =
      2 * ∫ ω, remainder T (H ω) (Y ω) ∂μ := by
  obtain ⟨K,_,hb⟩ := within T.continuous
  have h := (cost_int hh hy).bdd_mul
    (T.continuous.measurable.comp (measurable hh hy).1).aestronglyMeasurable
    ((point_cost hh hy).1.mono fun z hz => hb _ hz)
  simp only [Function.comp_apply] at h
  rw [integral_prod _ h,← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun ω => identity T (H ω) (Y ω))

end RegularCapacity.Connector
end
