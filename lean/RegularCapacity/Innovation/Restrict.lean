import RegularCapacity.Innovation.Adjoint
import MathFin.Probability.Brownian.MartingaleRepresentation

/-!
# Restrict the orthogonality identity to an event known initially
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Innovation

open MeasureTheory Filter Topology Set
open ProbabilityTheory Predictable
open MathFin.FilteredIto.CommonPredictable MathFin.FilteredIto.CommonIntegral
open MathFin.FilteredIto.CommonL2 MathFin.FilteredIto.CommonProcessGeneral
open scoped InnerProductSpace
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {F : Filtration NNReal m} {X : NNReal → Ω → ℝ} {s t : NNReal} {A : Set Ω}
variable (B : IsFilteredPreBrownian X F μ)
open MathFin.ItoIntegralL2
variable {D R V : Lp ℝ 2 μ} {E : Set Ω}

abbrev natural := natFiltration B.measurable_eval
abbrev raw := B.toIsPreBrownianReal.isFilteredPreBrownian B.measurable_eval

omit [IsProbabilityMeasure μ] in
theorem natural_le (s : NNReal) : natural B s ≤ F s := by
  apply iSup_le
  intro t
  apply iSup_le
  intro ht
  exact (B.stronglyAdapted t).measurable.comap_le.trans (F.mono ht)

theorem masked (ha : MeasurableSet[F 0] A) (hv : ⇑V =ᵐ[μ] A.indicator R)
    (he : ∀ g : Space μ F 1, ⟪R,J B g⟫_ℝ = 0) (g : Space μ (natural B) 1) :
    ⟪V,J (raw B) g⟫_ℝ = 0 := by
  let L := (innerSL ℝ V).comp (J (raw B))
  have hz : L = 0 := by
    apply ext_rectangleIndicators
    rintro _ ⟨s,t,hs,ht,E,hE,rfl⟩
    change ⟪V,J (raw B) (block μ hs ht hE)⟫_ℝ = 0
    have hm : MeasurableSet[F s] (A ∩ E) :=
      (F.mono (show (0:NNReal) ≤ s by positivity) _ ha).inter (natural_le B s _ hE)
    rw [← he (block μ hs ht hm),Response.pairing hv (step (raw B) hs ht hE),
      Response.pairing .rfl (step B hs ht hm)]
    apply integral_congr_ae
    refine .of_forall fun ω => ?_
    by_cases h : ω ∈ A <;> by_cases k : ω ∈ E <;> simp [h,k]
  exact DFunLike.congr_fun hz g

theorem natural_event (hc : ∀ ω, Continuous (fun t => X t ω))
    (he : ∀ g : Space μ (natural B) 1, ⟪V,J (raw B) g⟫_ℝ = 0)
    (hz : (∫ ω, V ω ∂μ) = 0) (hE : MeasurableSet[natural B 1] E) :
    (∫ ω in E, V ω ∂μ) = 0 := by
  have hm := (natural B).le 1 _ hE
  let Y : Lp ℝ 2 μ := indicatorConstLp 2 hm (measure_ne_top _ _) 1
  have hy : ⇑Y =ᵐ[μ] E.indicator (fun _ => (1:ℝ)) := indicatorConstLp_coeFn
  have hY : AEStronglyMeasurable[natural B 1] (⇑Y) μ :=
    (stronglyMeasurable_const.indicator hE).aestronglyMeasurable.congr hy.symm
  obtain ⟨φ,hφ,_⟩ := MathFin.exists_itoIntegral_representation
    B.toIsPreBrownianReal B.measurable_eval hc 1 Y hY
  let c := ∫ ω, Y ω ∂μ
  have hs : Y = Lp.const 2 μ c + J (raw B) φ := by
    apply Lp.ext
    filter_upwards [hφ,Lp.coeFn_const 2 μ c,Lp.coeFn_add (Lp.const 2 μ c)
      (J (raw B) φ)] with ω h₁ h₂ h₃
    rw [h₃,Pi.add_apply,h₂,h₁]
    rfl
  have hk : ⟪V,Lp.const 2 μ c⟫_ℝ = 0 := by
    rw [Response.pairing .rfl (Lp.coeFn_const _ _ _)]
    simp only [Function.const_apply,integral_mul_const,hz,zero_mul]
  have hI : (∫ ω in E, V ω ∂μ) = ⟪V,Y⟫_ℝ := (Predictable.integral_test V ⟨E,hm⟩).symm
  rw [hI,hs,inner_add_right,he,hk,add_zero]

theorem intersections (hc : ∀ ω, Continuous (fun t => X t ω))
    (ha : MeasurableSet[F 0] A) (hE : MeasurableSet[natural B 1] E)
    (he : ∀ g : Space μ F 1, ⟪R,J B g⟫_ℝ = 0) (hz : (∫ ω in A, R ω ∂μ) = 0) :
    (∫ ω in A ∩ E, R ω ∂μ) = 0 := by
  have hm := F.le 0 _ ha
  have hi := (Lp.memLp R).indicator hm.nullMeasurableSet
  let V := hi.toLp _
  have hv : ⇑V =ᵐ[μ] A.indicator R := hi.coeFn_toLp
  have hz' : (∫ ω, V ω ∂μ) = 0 := by rw [integral_congr_ae hv,integral_indicator hm,hz]
  have h := natural_event B hc (masked B ha hv he) hz' hE
  rw [integral_congr_ae (ae_restrict_of_ae hv),setIntegral_indicator hm,inter_comm] at h
  exact h

end RegularCapacity.Innovation
end
