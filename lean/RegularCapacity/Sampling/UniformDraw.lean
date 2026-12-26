import RegularCapacity.Sampling.Rotation
import RegularCapacity.Start.Monotone
import Mathlib.Probability.CDF
import Mathlib.Probability.Kernel.Representation

/-!
# A Gaussian source of uniform randomness for conditional sampling
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Sampling

open MeasureTheory Filter Topology Set
open ProbabilityTheory Columns Flow
open Smoothing (normal)
open scoped Real
variable {M N : Law} {t : ℝ} {ρ : Measure Static.Triple}

theorem normal_cdf_continuous : Continuous (cdf normal) := by
  have : NullSingletonClass normal := nullSingletonClass_gaussianReal one_ne_zero
  have he : ⇑(cdf normal) = fun b => ∫ _ in Iic b, (1:ℝ) ∂normal := by
    ext b
    simp [cdf_eq_real]
  rw [he]
  apply continuous_iff_continuousAt.mpr
  intro b
  have hi : IntegrableOn (fun _ => (1:ℝ)) (Iic (b+1)) normal :=
    (integrable_const _).integrableOn
  exact hi.continuousOn_Iic_primitive_Iic.continuousAt (Iic_mem_nhds (by linarith))

theorem normal_cdf_strict : StrictMono (cdf normal) := by
  have : normal.IsOpenPosMeasure := Start.normal_positive
  intro x y h
  have hp : 0 < normal (Ioc x y) :=
    lt_of_lt_of_le (isOpen_Ioo.measure_pos normal (nonempty_Ioo.mpr h))
      (measure_mono Ioo_subset_Ioc_self)
  have hd : Disjoint (Iic x) (Ioc x y) :=
    disjoint_left.mpr fun _ ha hb => (not_lt.mpr (mem_Iic.mp ha)) hb.1
  rw [cdf_eq_real,cdf_eq_real,← Iic_union_Ioc_eq_Iic h.le,measureReal_union hd measurableSet_Ioc]
  exact lt_add_of_pos_right _ (ENNReal.toReal_pos hp.ne' (measure_ne_top _ _))

def draw (x : ℝ) : unitInterval := ⟨cdf normal x,cdf_nonneg _ _,cdf_le_one _ _⟩

theorem draw_meas : Measurable draw := normal_cdf_continuous.measurable.subtype_mk

theorem inv_cdf {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) : ∃ x, cdf normal x = y := by
  obtain ⟨l,hl⟩ := ((tendsto_cdf_atBot normal).eventually (gt_mem_nhds hy.1)).exists
  obtain ⟨r,hr⟩ := ((tendsto_cdf_atTop normal).eventually (lt_mem_nhds hy.2)).exists
  have hlr : l < r := normal_cdf_strict.lt_iff_lt.mp (lt_trans hl hr)
  obtain ⟨x,_,he⟩ := intermediate_value_Icc hlr.le normal_cdf_continuous.continuousOn
    (show y ∈ Icc (cdf normal l) (cdf normal r) from ⟨hl.le,hr.le⟩)
  exact ⟨x,he⟩

theorem draw_law : MeasurePreserving draw normal volume := by
  refine ⟨draw_meas,Measure.ext_of_Iic _ _ fun y => ?_⟩
  rw [Measure.map_apply draw_meas measurableSet_Iic,unitInterval.volume_Iic]
  rcases y.2.1.eq_or_lt with hy|hy
  · have he : draw ⁻¹' Iic y = ∅ := by
      ext x
      change cdf normal x ≤ (y:ℝ) ↔ False
      rw [← hy]
      exact iff_false_intro (not_le.mpr ((cdf_nonneg _ _).trans_lt
        (normal_cdf_strict (show x-1 < x by linarith))))
    simp [he,← hy]
  rcases y.2.2.eq_or_lt with hy'|hy'
  · have he : draw ⁻¹' Iic y = univ := by
      ext x
      change cdf normal x ≤ (y:ℝ) ↔ True
      exact iff_true_intro ((cdf_le_one _ _).trans_eq hy'.symm)
    simp [he,hy']
  obtain ⟨x,hx⟩ := inv_cdf ⟨hy,hy'⟩
  have he : draw ⁻¹' Iic y = Iic x := by
    ext z
    change cdf normal z ≤ (y:ℝ) ↔ z ≤ x
    rw [← hx,normal_cdf_strict.le_iff_le]
  rw [he,← hx,ofReal_cdf]

end RegularCapacity.Sampling
end

/-!
# Disintegrate a joint law into updates with an independent normal seed
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Sampling

open MeasureTheory Filter Topology Set
open ProbabilityTheory Columns Flow
open Smoothing (normal)
open scoped Real
variable {M N : Law} {t : ℝ} {ρ : Measure Static.Triple}

theorem realize_kernel {A : Type*} [MeasurableSpace A] (ν : Measure A) [IsProbabilityMeasure ν]
    (κ : Kernel A ℝ) [IsMarkovKernel κ] :
    ∃ F : A × ℝ → ℝ, MeasurePreserving (fun z => (z.1,F z)) (ν.prod normal)
      (ν.compProd κ) := by
  obtain ⟨f,hf,he⟩ := κ.exists_measurable_map_eq_unitInterval
  let F (z : A × ℝ) := f z.1 (draw z.2)
  have hm : Measurable F := hf.comp (measurable_fst.prodMk (draw_meas.comp measurable_snd))
  have hp := measurable_fst.prodMk hm
  refine ⟨F,hp,?_⟩
  ext S hS
  rw [Measure.map_apply hp hS,Measure.prod_apply (hp hS),Measure.compProd_apply hS]
  apply lintegral_congr
  intro x
  have hx : Measurable (f x) := hf.comp measurable_prodMk_left
  have hm' := measurable_prodMk_left (x := x) hS
  rw [← he x,Measure.map_apply hx hm',← draw_law.map_eq,Measure.map_apply draw_meas (hx hm')]
  rfl

abbrev pairLaw := normal.prod normal
abbrev Update := ℝ × (ℝ × ℝ) → ℝ

def triple (F : Update) (z : ℝ × (ℝ × ℝ)) : Static.Triple := ((z.1,z.2.1),F z)

theorem Plan.realize [IsProbabilityMeasure ρ] (h : Plan M N t ρ) :
    ∃ F : Update, MeasurePreserving (triple F) (M.μ.prod pairLaw) ρ := by
  obtain ⟨f,hf⟩ := realize_kernel ρ.fst ρ.condKernel
  rw [ρ.disintegrate ρ.condKernel,show ρ.fst = base M from h.fst] at hf
  let e := (measurePreserving_prodAssoc M.μ normal normal).symm
  exact ⟨fun z => f ((z.1,z.2.1),z.2.2),hf.comp e⟩

end RegularCapacity.Sampling
end

/-!
# Mean and covariance of the realized update
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Sampling

open MeasureTheory Filter Topology Set
open ProbabilityTheory Columns Flow
open Smoothing (normal)
open scoped Real
variable {M N : Law} {t : ℝ} {ρ : Measure Static.Triple}

structure Transition (M N : Law) (t : ℝ) (F : Update) : Prop where
  law : MeasurePreserving F (M.μ.prod pairLaw) N.μ
  mean : ∀ᵐ x ∂M.μ, (∫ z, F (x,z) ∂pairLaw) = x
  cov : (∫ z, z.2.1*F z ∂M.μ.prod pairLaw) = t

theorem Plan.transition [IsProbabilityMeasure ρ] (h : Plan M N t ρ) :
    ∃ F, Transition M N t F := by
  obtain ⟨F,hF⟩ := h.realize
  have he : MeasurePreserving F (M.μ.prod pairLaw) N.μ :=
    (show MeasurePreserving Prod.snd ρ N.μ from ⟨measurable_snd,h.snd⟩).comp hF
  refine ⟨F,he,?_,?_⟩
  · have hi := (Connector.bounded_law he).int
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ id hi.integral_prod_left
      (M.integrable continuous_id) ?_
    intro S hS _
    calc
      _ = ∫ z in S ×ˢ (univ : Set (ℝ × ℝ)), F z ∂M.μ.prod pairLaw := by
        rw [setIntegral_prod _ hi.integrableOn]
        simp only [setIntegral_univ]
      _ = ∫ z in Static.start ⁻¹' S, z.2 ∂ρ := by
        have hm : Measurable Static.start := measurable_fst.fst
        rw [Connector.pull_set hF (hm hS) measurable_snd,
          show triple F ⁻¹' (Static.start ⁻¹' S) = S ×ˢ (univ : Set (ℝ × ℝ)) by
            ext z; simp [triple,Static.start]]
        rfl
      _ = _ := h.row S hS
  · rw [← h.cov,← Polarization.pull hF (g := fun z => z.1.2*z.2)
      (measurable_fst.snd.mul measurable_snd).aestronglyMeasurable]
    rfl

theorem update {δ : ℝ} {k i : ℕ} {P : Path} (hp : Full P) (hd : Uniform δ k)
    (hi : i < k) (ht : t ∈ Icc 0 (√(cell P δ i))) :
    ∃ F, Transition (marginal P δ i) (marginal P δ (i+1)) t F := by
  obtain ⟨ρ,hρ,h⟩ := plan hp hd hi ht
  exact h.transition

end RegularCapacity.Sampling
end
