import RegularCapacity.Innovation.Adjoint

/-!
# Recovering a local energy bound from tests supported inside a time band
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

variable {a b : NNReal}

theorem band_eq (f g : Space μ F 1)
    (he : ∀ s t : NNReal, a ≤ s → ∀ hs : s ≤ t, t ≤ b → ∀ ht : t ≤ 1, ∀ A : Set Ω,
      ∀ ha : MeasurableSet[F s] A, ⟪f,block μ hs ht ha⟫_ℝ = ⟪g,block μ hs ht ha⟫_ℝ) :
    ⇑f =ᵐ[(domain μ F 1).restrict (Ioc a b ×ˢ (univ : Set Ω))] ⇑g := by
  let : MeasurableSpace (NNReal × Ω) := F.predictable
  let S := Ioc a b ×ˢ (univ : Set Ω)
  have hm : MeasurableSet S := measurableSet_predictable_Ioc_prod _ _ MeasurableSet.univ
  let r (x : Space μ F 1) := ((Lp.memLp x).indicator hm.nullMeasurableSet).toLp _
  have hx (x : Space μ F 1) : ⇑(r x) =ᵐ[domain μ F 1] S.indicator x := MemLp.coeFn_toLp _
  have hi (x : Space μ F 1) {s t : NNReal} (hs : s ≤ t) (ht : t ≤ 1)
      {A : Set Ω} (ha : MeasurableSet[F s] A) :
      ⟪r x,block μ hs ht ha⟫_ℝ =
        ∫ z in Ioc (max s a) (min t b) ×ˢ A, x z ∂domain μ F 1 := by
    rw [block_inner,integral_congr_ae (ae_restrict_of_ae (hx x)),setIntegral_indicator hm]
    simp only [S,prod_inter_prod,Ioc_inter_Ioc,inter_univ]
  have hk : innerSL ℝ (r f) = innerSL ℝ (r g) := by
    apply ext_rectangleIndicators
    rintro _ ⟨s,t,hs,ht,A,ha,rfl⟩
    change ⟪r f,block μ hs ht ha⟫_ℝ = ⟪r g,block μ hs ht ha⟫_ℝ
    rw [hi,hi]
    rcases le_total (max s a) (min t b) with hab|hab
    · have hA : MeasurableSet[F (max s a)] A := F.mono (le_max_left _ _) _ ha
      have hw := he _ _ (le_max_right _ _) hab (min_le_right _ _) ((min_le_left _ _).trans ht) _ hA
      rw [block_inner,block_inner] at hw
      exact hw
    rw [Ioc_eq_empty_of_le hab,empty_prod,setIntegral_empty,setIntegral_empty]
  have hfg : r f = r g := by
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [inner_sub_left]
    exact sub_eq_zero.mpr (DFunLike.congr_fun hk _)
  have hy : S.indicator (⇑f) =ᵐ[domain μ F 1] S.indicator (⇑g) :=
    (hx f).symm.trans (by rw [hfg]; exact hx g)
  filter_upwards [ae_restrict_of_ae hy,ae_restrict_mem hm] with z hz hS
  rw [indicator_of_mem hS,indicator_of_mem hS] at hz
  exact hz

omit [IsProbabilityMeasure μ] in
theorem norm_integral (g : Space μ F 1) :
    (∫ z, g z ^ 2 ∂domain μ F 1) = ‖g‖^2 := by
  let : MeasurableSpace (NNReal × Ω) := F.predictable
  rw [← real_inner_self_eq_norm_sq,Response.pairing .rfl .rfl]
  simp only [sq]

theorem cost (f : Space μ F 1) (D : Lp ℝ 2 μ)
    (he : ∀ s t : NNReal, a ≤ s → ∀ hs : s ≤ t, t ≤ b → ∀ ht : t ≤ 1, ∀ A : Set Ω,
      ∀ ha : MeasurableSet[F s] A, ⟪f,block μ hs ht ha⟫_ℝ = ⟪D,J B (block μ hs ht ha)⟫_ℝ) :
    (∫ z in Ioc a b ×ˢ (univ : Set Ω), f z ^ 2 ∂domain μ F 1) ≤ ‖D‖^2 := by
  let : MeasurableSpace (NNReal × Ω) := F.predictable
  have h := band_eq (a := a) (b := b) f (fit B D) (by
    intro s t hu hs hv ht A ha
    rw [inner]
    exact he s t hu hs hv ht A ha)
  have hi := (memLp_two_iff_integrable_sq (Lp.stronglyMeasurable (fit B D)).aestronglyMeasurable).mp
    (Lp.memLp (fit B D))
  refine (integral_congr_ae (h.pow_const 2)).le.trans ?_
  refine (setIntegral_le_integral hi (.of_forall fun _ => sq_nonneg _)).trans ?_
  rw [norm_integral]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_fit B D) 2

end RegularCapacity.Innovation
end
