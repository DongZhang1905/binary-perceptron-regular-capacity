import RegularCapacity.Predictable.Rectangles

/-!
# Predictable interval tests force a pointwise bound on the integrand
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Predictable

open MeasureTheory Filter Topology Set
open MathFin.FilteredIto.CommonPredictable
open scoped InnerProductSpace
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {F : Filtration NNReal m} {T s t : NNReal} {A : Set Ω}

theorem negative_unit (hs : s ≤ t) (ht : t ≤ T) (ha : MeasurableSet[F s] A) :
    ⟪Lp.const 2 (domain μ F T) (-1:ℝ),block μ hs ht ha⟫_ℝ =
    -‖block μ hs ht ha‖^2 := by
  let : MeasurableSpace (NNReal × Ω) := F.predictable
  have hx := block_eq (μ := μ) hs ht ha
  rw [← real_inner_self_eq_norm_sq,
    Response.pairing (Lp.coeFn_const _ _ _) hx,Response.pairing hx hx,← integral_neg]
  apply integral_congr_ae
  exact .of_forall fun z => by by_cases h : z ∈ Ioc s t ×ˢ A <;> simp [h]

theorem bounds (f : Space μ F T)
    (h : ∀ s t : NNReal, ∀ hs : s < t, ∀ ht : t ≤ T, ∀ A : Set Ω, ∀ ha : MeasurableSet[F s] A,
      -‖block μ hs.le ht ha‖^2 ≤ ⟪f,block μ hs.le ht ha⟫_ℝ ∧
        ⟪f,block μ hs.le ht ha⟫_ℝ ≤ 0) :
    ∀ᵐ z ∂domain μ F T, f z ∈ Icc (-1:ℝ) 0 := by
  let : MeasurableSpace (NNReal × Ω) := F.predictable
  have hl : ⇑(Lp.const 2 (domain μ F T) (-1:ℝ)) ≤ᵐ[domain μ F T] ⇑f := by
    apply extend_predictable
    intro u v hu hv E he
    rw [← block_inner _ hu.le hv he,← block_inner _ hu.le hv he,negative_unit]
    exact (h u v hu hv E he).1
  have hr : ⇑f ≤ᵐ[domain μ F T] ⇑(0 : Space μ F T) := by
    apply extend_predictable
    intro u v hu hv E he
    rw [← block_inner _ hu.le hv he,← block_inner _ hu.le hv he,inner_zero_left]
    exact (h u v hu hv E he).2
  filter_upwards [hl,hr,Lp.coeFn_const 2 (domain μ F T) (-1:ℝ),Lp.coeFn_zero ℝ 2 (domain μ F T)]
    with z h₁ h₂ h₃ h₄
  exact ⟨h₃.symm.le.trans h₁,h₂.trans h₄.le⟩

end RegularCapacity.Predictable
end
