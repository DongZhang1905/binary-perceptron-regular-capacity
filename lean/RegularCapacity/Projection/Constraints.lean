import RegularCapacity.Projection.Canonical
import RegularCapacity.Projection.Nested

/-!
# Closed convex constraints on one correction

All remaining-variance conditions are kept at once, including the
uncountable family of prediction times. The expected deficit is
bounded by closed half-spaces indexed by unit tests.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Projection

open MeasureTheory Filter Topology

open scoped InnerProductSpace

theorem closed_forall {X : Type*} [TopologicalSpace X] {I : Sort*} {P : I → X → Prop}
    (h : ∀ i, IsClosed {x | P i x}) : IsClosed {x | ∀ i, P i x} := by
  rw [show {x | ∀ i, P i x} = ⋂ i, {x | P i x} by ext; simp]
  exact isClosed_iInter h

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {a A L u v : ℝ} {x y : H} {F : Past H} {tail : ℝ → ℝ}

theorem norm_mix (ha : 0 ≤ a) (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u+v = 1)
    (hx : a*‖x‖^2 ≤ L) (hy : a*‖y‖^2 ≤ L) :
    a*‖u • x + v • y‖^2 ≤ L := by
  have h : ‖u • x + v • y‖ ≤ max ‖x‖ ‖y‖ := by
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hu,abs_of_nonneg hv]
    apply (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ ‖y‖) hu)
      (mul_le_mul_of_nonneg_left (le_max_right ‖x‖ _) hv)).trans
    rw [← add_mul,hs,one_mul]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2) ha).trans
  exact (max_choice ‖x‖ ‖y‖).elim (fun h' => by rw [h']; exact hx)
    (fun h' => by rw [h']; exact hy)

theorem within_convex (F : Past H) (ha : 0 ≤ a) (A : ℝ) (tail : ℝ → ℝ) :
    Convex ℝ {x | Within F a A tail x} := by
  intro x hx y hy u v hu hv hs
  refine ⟨norm_mix ha hu hv hs hx.1 hy.1,?_⟩
  intro r hr
  have he : F.residual r (u • x+v • y) = u • F.residual r x+v • F.residual r y := by
    simp only [Past.residual,Past.predict,map_add,map_smul,smul_sub]
    abel
  rw [he]
  exact norm_mix ha hu hv hs (hx.2 r hr) (hy.2 r hr)

theorem within_closed (F : Past H) (a A : ℝ) (tail : ℝ → ℝ) :
    IsClosed {x | Within F a A tail x} := by
  change IsClosed ({x : H | a*‖x‖^2 ≤ A} ∩
    {x | ∀ r ∈ Set.Icc (0:ℝ) 1, a*‖F.residual r x‖^2 ≤ tail r})
  refine IsClosed.inter ?_ ?_
  · exact isClosed_le (continuous_const.mul (continuous_norm.pow 2)) continuous_const
  apply closed_forall
  intro r
  apply closed_forall
  intro _
  exact isClosed_le (continuous_const.mul
    ((continuous_id.sub (F.space r).starProjection.continuous).norm.pow 2)) continuous_const

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
variable {D Z : Lp ℝ 2 μ}

def target (F : Past (Lp ℝ 2 μ)) (a A : ℝ) (tail : ℝ → ℝ) (Z : Lp ℝ 2 μ) (ε : ℝ) :=
  {D | Within F a A tail D ∧ ∀ ξ, UnitTest ξ → -⟪Z+D,ξ⟫_ℝ ≤ ε}

omit [IsFiniteMeasure μ] in
theorem target_closed (F : Past (Lp ℝ 2 μ)) (a A : ℝ) (tail : ℝ → ℝ) (Z : Lp ℝ 2 μ) (ε : ℝ) :
    IsClosed (target F a A tail Z ε) := by
  change IsClosed ({x | Within F a A tail x} ∩
    {x | ∀ ξ, UnitTest ξ → -⟪Z+x,ξ⟫_ℝ ≤ ε})
  refine (within_closed F a A tail).inter ?_
  apply closed_forall
  intro ξ
  apply closed_forall
  intro _
  exact isClosed_le (((continuous_const.add continuous_id).inner
    (𝕜 := ℝ) continuous_const).neg) continuous_const

omit [IsFiniteMeasure μ] in
theorem target_convex (F : Past (Lp ℝ 2 μ)) (ha : 0 ≤ a) (A : ℝ)
    (tail : ℝ → ℝ) (Z : Lp ℝ 2 μ) (ε : ℝ) :
    Convex ℝ (target F a A tail Z ε) := by
  intro x hx y hy u v hu hv hs
  refine ⟨within_convex F ha A tail hx.1 hy.1 hu hv hs,?_⟩
  intro ξ hξ
  have he : Z + (u • x + v • y) = u • (Z+x)+v • (Z+y) := by
    rw [smul_add,smul_add,add_add_add_comm,← add_smul,hs,one_smul]
  rw [he,inner_add_left,real_inner_smul_left,real_inner_smul_left]
  linarith only [mul_le_mul_of_nonneg_left (hx.2 ξ hξ) hu,
    mul_le_mul_of_nonneg_left (hy.2 ξ hξ) hv,congrArg (fun t => t*ε) hs]

theorem target_iff {F : Past (Lp ℝ 2 μ)} {ε : ℝ} :
    D ∈ target F a A tail Z ε ↔ Within F a A tail D ∧ deficit (Z+D) ≤ ε := by
  constructor
  · rintro ⟨h,h'⟩
    obtain ⟨ξ,hξ,he⟩ := deficit_attained (Z+D)
    exact ⟨h,he.ge.trans (h' ξ hξ)⟩
  · exact fun h => ⟨h.1,fun _ hξ => (deficit_bound _ hξ).trans h.2⟩

end RegularCapacity.Projection
end
