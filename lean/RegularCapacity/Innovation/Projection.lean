import RegularCapacity.Innovation.Restrict

/-!
# Projecting the terminal random variable onto an initially enlarged Brownian filtration
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Innovation

open MeasureTheory Filter Topology Set
open ProbabilityTheory Predictable
open MathFin.FilteredIto.CommonPredictable MathFin.FilteredIto.CommonIntegral
open MathFin.FilteredIto.CommonL2 MathFin.FilteredIto.CommonProcessGeneral
open scoped InnerProductSpace
variable {Ω : Type*} {G : MeasurableSpace Ω} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {F : Filtration NNReal m} {X : NNReal → Ω → ℝ} {s t : NNReal} {A : Set Ω}
variable (B : IsFilteredPreBrownian X F μ)
open MathFin.ItoIntegralL2
variable {D R V : Lp ℝ 2 μ} {E : Set Ω}

def rectangles (G N : MeasurableSpace Ω) : Set (Set Ω) :=
  {U | ∃ A E : Set Ω, MeasurableSet[G] A ∧ MeasurableSet[N] E ∧ U = A ∩ E}

omit m in
theorem generated (G N : MeasurableSpace Ω) :
    G ⊔ N = MeasurableSpace.generateFrom (rectangles G N) := by
  apply le_antisymm
  · apply sup_le
    · intro A hA
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨A,univ,hA,MeasurableSet.univ,(inter_univ A).symm⟩
    intro E hE
    exact MeasurableSpace.measurableSet_generateFrom
      ⟨univ,E,MeasurableSet.univ,hE,(univ_inter E).symm⟩
  apply MeasurableSpace.generateFrom_le
  rintro _ ⟨A,E,ha,he,rfl⟩
  exact (show MeasurableSet[G ⊔ N] A from le_sup_left (a := G) (b := N) A ha).inter
    (le_sup_right (a := G) (b := N) E he)

omit m in
theorem pi_rect (G N : MeasurableSpace Ω) : IsPiSystem (rectangles G N) := by
  rintro _ ⟨A,E,ha,he,rfl⟩ _ ⟨A',E',ha',he',rfl⟩ _
  exact ⟨A ∩ A',E ∩ E',ha.inter ha',he.inter he',by ext x; simp only [mem_inter_iff]; tauto⟩


theorem joint_zero (hc : ∀ ω, Continuous (fun t => X t ω))
    (hG : G ≤ F 0) (hF : F 1 = G ⊔ natural B 1)
    (he : ∀ g : Space μ F 1, ⟪R,J B g⟫_ℝ = 0)
    (hz : ∀ A, MeasurableSet[G] A → (∫ ω in A, R ω ∂μ) = 0)
    (hE : MeasurableSet[F 1] E) : (∫ ω in E, R ω ∂μ) = 0 := by
  have hi := (Lp.memLp R).integrable (by norm_num : (1:ENNReal) ≤ 2)
  have ht : (∫ ω, R ω ∂μ) = 0 := by simpa using hz univ MeasurableSet.univ
  refine MeasurableSpace.induction_on_inter
    (C := fun S _ => (∫ ω in S, R ω ∂μ) = 0)
    (hF.trans (generated G (natural B 1))) (pi_rect _ _) setIntegral_empty ?_ ?_ ?_ E hE
  · rintro _ ⟨A,S,ha,hs,rfl⟩
    exact intersections B hc (hG _ ha) hs he (hz _ ha)
  · intro S hs hv
    have hx := integral_add_compl (F.le _ _ hs) hi
    rw [hv,zero_add,ht] at hx
    exact hx
  intro S hs hm hv
  rw [integral_iUnion (fun i => F.le _ _ (hm i)) hs hi.integrableOn]
  simp [hv]

theorem projection (hc : ∀ ω, Continuous (fun t => X t ω))
    (hG : G ≤ F 0) (hF : F 1 = G ⊔ natural B 1)
    (hz : ∀ A, MeasurableSet[G] A → (∫ ω in A, D ω ∂μ) = 0) :
    ⇑(J B (fit B D)) =ᵐ[μ] μ[D | F 1] := by
  let Y := J B (fit B D)
  let R := D - Y
  have hi (V : Lp ℝ 2 μ) := (Lp.memLp V).integrable (by norm_num : (1:ENNReal) ≤ 2)
  have hs (A : Set Ω) : (∫ ω in A, R ω ∂μ) =
      (∫ ω in A, D ω ∂μ) - ∫ ω in A, Y ω ∂μ := by
    rw [integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_sub D Y))]
    exact integral_sub (hi D).integrableOn (hi Y).integrableOn
  have hx (A) (ha : MeasurableSet[G] A) : (∫ ω in A, R ω ∂μ) = 0 := by
    rw [hs,hz _ ha,← setIntegral_condExp (F.le 0) (hi Y) (hG _ ha),
      integral_congr_ae (ae_restrict_of_ae (centered B (fit B D))),integral_zero,sub_zero]
  refine ae_eq_condExp_of_forall_setIntegral_eq (F.le _) (hi D)
    (fun _ _ _ => (hi Y).integrableOn) ?_ (terminal B _)
  intro A ha _
  exact (sub_eq_zero.mp ((hs A).symm.trans
    (joint_zero B hc hG hF (orthogonal B D) hx ha))).symm

end RegularCapacity.Innovation
end
