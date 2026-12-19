import RegularCapacity.Predictable.Extension
import MathFin.Probability.Brownian.Ito.Filtered.CommonPredictable

/-!
# Testing order on predictable rectangles inside a deterministic horizon
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Predictable

open MeasureTheory Filter Topology Set
open MathFin.FilteredIto.CommonPredictable
open scoped InnerProductSpace
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {F : Filtration NNReal m} {T s t : NNReal} {A : Set Ω}

abbrev domain (μ : Measure Ω) (F : Filtration NNReal m) (T : NNReal) :=
  trimMeasureT (μ := μ) T F

abbrev Space (μ : Measure Ω) (F : Filtration NNReal m) (T : NNReal) :=
  Lp ℝ 2 (domain μ F T)

theorem extend_predictable (f g : Space μ F T)
    (h : ∀ s t : NNReal, s < t → t ≤ T → ∀ A : Set Ω, MeasurableSet[F s] A →
      (∫ z in Ioc s t ×ˢ A, f z ∂domain μ F T) ≤ ∫ z in Ioc s t ×ˢ A, g z ∂domain μ F T) :
    ⇑f ≤ᵐ[domain μ F T] ⇑g := by
  let : MeasurableSpace (NNReal × Ω) := F.predictable
  have full := ae_fst_mem_Ioc_trimMeasureT (μ := μ) T F
  apply extend F.isSetSemiring_predictableRectangles _ (generateFrom_predictableRect F).symm
  · rintro _ (⟨A,hA,rfl⟩|⟨u,v,huv,A,hA,rfl⟩)
    · have he : ({⊥} ×ˢ A : Set (NNReal × Ω)) =ᵐ[domain μ F T] ∅ := by
        filter_upwards [full] with z hz
        change (z.1 = 0 ∧ z.2 ∈ A) ↔ False
        simp [ne_of_gt hz.1]
      rw [setIntegral_congr_set he,setIntegral_congr_set he,setIntegral_empty,setIntegral_empty]
    rcases lt_or_ge u T with hu|hu
    · have he : (Ioc u v ×ˢ A) =ᵐ[domain μ F T] (Ioc u (min v T) ×ˢ A) := by
        filter_upwards [full] with z hz
        simp only [mem_prod,mem_Ioc,le_min_iff,hz.2,and_true]
      rw [setIntegral_congr_set he,setIntegral_congr_set he]
      exact h _ _ (lt_min huv hu) (min_le_right v T) A hA
    have he : (Ioc u v ×ˢ A) =ᵐ[domain μ F T] ∅ := by
      filter_upwards [full] with z hz
      change ((u < z.1 ∧ z.1 ≤ v) ∧ z.2 ∈ A) ↔ False
      simp [not_lt.mpr (hz.2.trans hu)]
    rw [setIntegral_congr_set he,setIntegral_congr_set he,setIntegral_empty,setIntegral_empty]
  refine ⟨{Ioc 0 T ×ˢ (univ : Set Ω)},countable_singleton _,singleton_subset_iff.mpr
    (F.Ioc_prod_mem_predictableRectangles _ _ MeasurableSet.univ),?_⟩
  rw [sUnion_singleton]
  exact (ae_iff (p := fun z : NNReal × Ω => z ∈ Ioc 0 T ×ˢ (univ : Set Ω))).mp
    (full.mono (fun _ hz => ⟨hz,mem_univ _⟩))

def block (μ : Measure Ω) [IsProbabilityMeasure μ] (hs : s ≤ t) (ht : t ≤ T)
    (ha : MeasurableSet[F s] A) : Space μ F T :=
  simpleAssemblyT T F (iocSPT F hs ht ha)

theorem block_eq (hs : s ≤ t) (ht : t ≤ T) (ha : MeasurableSet[F s] A) :
    ⇑(block μ hs ht ha) =ᵐ[domain μ F T] (Ioc s t ×ˢ A).indicator (fun _ => (1:ℝ)) :=
  ae_simpleAssemblyT_iocSPT F hs ht ha

theorem block_inner (f : Space μ F T) (hs : s ≤ t) (ht : t ≤ T)
    (ha : MeasurableSet[F s] A) :
    ⟪f,block μ hs ht ha⟫_ℝ = ∫ z in Ioc s t ×ˢ A, f z ∂domain μ F T := by
  let : MeasurableSpace (NNReal × Ω) := F.predictable
  let R : MeasuredSets (domain μ F T) :=
    ⟨Ioc s t ×ˢ A,measurableSet_predictable_Ioc_prod s t ha⟩
  have he : block μ hs ht ha = test R :=
    Lp.ext ((block_eq hs ht ha).trans indicatorConstLp_coeFn.symm)
  rw [he]
  exact integral_test f R

end RegularCapacity.Predictable
end
