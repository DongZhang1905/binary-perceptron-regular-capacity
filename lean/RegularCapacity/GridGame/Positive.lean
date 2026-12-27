import RegularCapacity.GridGame.Ladder

/-!
# Self-duality of the positive cone and relaxed terminal constraints
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GridGame

open MeasureTheory Filter Topology Set
open Mesh Projection
open scoped Real InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {n i j : ℕ} {t : ℕ → ℝ} {a b ε : ℝ}
  {K : Set (Lp ℝ 2 μ)} {X Y Z U V : Lp ℝ 2 μ}

def Up (X : Lp ℝ 2 μ) := ∀ᵐ ω ∂μ, 0 ≤ X ω

omit [IsFiniteMeasure μ] in
theorem up_zero : Up (0 : Lp ℝ 2 μ) := by
  filter_upwards [Lp.coeFn_zero ℝ 2 μ] with ω hω
  rw [hω]
  exact le_rfl

omit [IsFiniteMeasure μ] in
theorem Up.add (hx : Up X) (hy : Up Y) : Up (X+Y) := by
  filter_upwards [hx,hy,Lp.coeFn_add X Y] with ω h₁ h₂ h
  rw [h];exact add_nonneg h₁ h₂

omit [IsFiniteMeasure μ] in
theorem Up.smul (hx : Up X) (ha : 0 ≤ a) : Up (a • X) := by
  filter_upwards [hx,Lp.coeFn_smul a X] with ω h₁ h
  rw [h];exact mul_nonneg ha h₁

omit [IsFiniteMeasure μ] in
theorem Up.pair (hx : Up X) (hy : Up Y) : 0 ≤ ⟪X,Y⟫_ℝ := by
  rw [L2.inner_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hx,hy] with ω hx hy
  rw [Real.inner_apply]
  exact mul_nonneg hx hy

theorem dual_up (h : ∀ Y, Up Y → 0 ≤ ⟪X,Y⟫_ℝ) : Up X := by
  obtain ⟨Y,hy,he⟩ := deficit_attained X
  apply deficit_zero
  exact le_antisymm (he.ge.trans (neg_nonpos.mpr (h Y (hy.mono fun _ hh => hh.1))))
    (deficit_nonneg _)

def Relax (K : Set (Lp ℝ 2 μ)) (Z : Lp ℝ 2 μ) (ε : ℝ) :=
  {X | X ∈ K ∧ ∀ Y, Up Y → -⟪Z+X,Y⟫_ℝ ≤ ε*‖Y‖}

omit [IsFiniteMeasure μ] in
theorem relax_closed (hc : IsClosed K) (Z : Lp ℝ 2 μ) (ε : ℝ) :
    IsClosed (Relax K Z ε) := by
  change IsClosed (K ∩ {X | ∀ Y, Up Y → -⟪Z+X,Y⟫_ℝ ≤ ε*‖Y‖})
  refine hc.inter (closed_forall (fun Y => closed_forall fun _ => ?_))
  exact isClosed_le (((continuous_const.add continuous_id).inner
    (𝕜 := ℝ) continuous_const).neg) continuous_const

omit [IsFiniteMeasure μ] in
theorem relax_convex (hv : Convex ℝ K) (Z : Lp ℝ 2 μ) (ε : ℝ) :
    Convex ℝ (Relax K Z ε) := by
  intro x hx y hy u v hu hw hs
  refine ⟨hv hx.1 hy.1 hu hw hs,fun ξ hξ => ?_⟩
  have he : Z + (u • x + v • y) = u • (Z+x)+v • (Z+y) := by
    rw [smul_add,smul_add,add_add_add_comm,← add_smul,hs,one_smul]
  rw [he,inner_add_left,real_inner_smul_left,real_inner_smul_left]
  linarith only [mul_le_mul_of_nonneg_left (hx.2 ξ hξ) hu,
    mul_le_mul_of_nonneg_left (hy.2 ξ hξ) hw,congrArg (fun b => b*(ε*‖ξ‖)) hs]

def cover (K : Set (Lp ℝ 2 μ)) := {Z | ∃ X ∈ K, Up (Z+X)}

omit [IsFiniteMeasure μ] in
theorem cover_convex (hv : Convex ℝ K) : Convex ℝ (cover K) := by
  rintro U ⟨X,hX,hx⟩ V ⟨Y,hY,hy⟩ a b ha hb he
  refine ⟨_,hv hX hY ha hb he,?_⟩
  rw [add_add_add_comm,← smul_add,← smul_add]
  exact (hx.smul ha).add (hy.smul hb)

end RegularCapacity.GridGame
end

/-!
# Closedness and a positive separating direction from the nearest point
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GridGame

open MeasureTheory Filter Topology Set
open Mesh Projection
open scoped Real InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {n i j : ℕ} {t : ℕ → ℝ} {a b ε : ℝ}
  {K : Set (Lp ℝ 2 μ)} {X Y Z U V : Lp ℝ 2 μ}

theorem cover_closed (hc : IsClosed K) (hv : Convex ℝ K) (hb : ∀ X ∈ K, ‖X‖ ^ 2 ≤ 1) :
    IsClosed (cover K) := by
  suffices h : closure (cover K) ⊆ cover K by
    exact (subset_antisymm h subset_closure) ▸ isClosed_closure
  intro Z hZ
  let δ := fun i : ℕ => 1 / ((i:ℝ)+1)
  have hm : Antitone fun i => Relax K Z (δ i) := by
    intro i j hij X hx
    have hde : δ j ≤ δ i := one_div_le_one_div_of_le (by positivity) (by gcongr)
    exact ⟨hx.1,fun Y hy => (hx.2 Y hy).trans (mul_le_mul_of_nonneg_right hde (norm_nonneg _))⟩
  have hh (i : ℕ) : ∃ X ∈ Relax K Z (δ i), ‖X‖^2 ≤ 1 := by
    obtain ⟨W,⟨X,hX,hu⟩,hd⟩ := Metric.mem_closure_iff.mp hZ (δ i) (by unfold δ;positivity)
    rw [dist_comm,dist_eq_norm] at hd
    refine ⟨X,⟨hX,fun Y hy => ?_⟩,hb X hX⟩
    have h₁ := hu.pair hy
    have h₂ := (le_abs_self _).trans (abs_real_inner_le_norm (W-Z) Y)
    rw [inner_add_left] at h₁ ⊢
    rw [inner_sub_left] at h₂
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hd.le (norm_nonneg Y)]
  obtain ⟨X,hX⟩ := nested_limit (fun i => relax_closed hc Z (δ i))
    (fun i => relax_convex hv Z (δ i)) hm hh
  refine ⟨X,(hX 0).1,dual_up (fun Y hy => ?_)⟩
  have hs : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have he := ge_of_tendsto (hs.mul_const ‖Y‖) (Eventually.of_forall fun i => (hX i).2 Y hy)
  simpa only [zero_mul,neg_nonpos] using he

omit [IsFiniteMeasure μ] in
theorem neg_cover (hx : X ∈ K) : -X ∈ cover K :=
  ⟨X,hx,by rw [neg_add_cancel];exact up_zero⟩

/-- The displacement from the infeasible point to its nearest feasible
point is nonnegative. The strict margin is its squared norm. -/
theorem positive_separator (hc : IsClosed K) (hv : Convex ℝ K)
    (hb : ∀ X ∈ K, ‖X‖ ^ 2 ≤ 1) (h₀ : (0 : Lp ℝ 2 μ) ∈ K)
    (hz : Z ∉ cover K) :
    ∃ ξ, Up ξ ∧ ∀ X ∈ K, ⟪ξ,X⟫_ℝ < -⟪Z,ξ⟫_ℝ := by
  obtain ⟨V,hV,hd⟩ := exists_norm_eq_iInf_of_complete_convex ⟨_,neg_cover h₀⟩
    (cover_closed hc hv hb).isComplete (cover_convex hv) Z
  have hs := (norm_eq_iInf_iff_real_inner_le_zero (cover_convex hv) hV).mp hd
  let ξ := V-Z
  have hdiff : Z-V = -ξ := (neg_sub V Z).symm
  have hpos : 0 < ⟪ξ,ξ⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (by rintro rfl; contradiction)))
  refine ⟨ξ,dual_up fun Y hy => ?_,fun X hx => ?_⟩
  · obtain ⟨U,hU,hu⟩ := hV
    have h' : V+Y ∈ cover K :=
      ⟨U,hU,by rw [add_right_comm];exact hu.add hy⟩
    have he := hs (V+Y) h'
    rwa [hdiff,add_sub_cancel_left,inner_neg_left,neg_nonpos] at he
  have he := hs (-X) (neg_cover hx)
  rw [hdiff,inner_neg_left,inner_sub_right,inner_neg_right] at he
  have he' : ⟪ξ,ξ⟫_ℝ = ⟪ξ,V⟫_ℝ-⟪ξ,Z⟫_ℝ := inner_sub_right _ _ _
  rw [real_inner_comm ξ Z]
  linarith only [he,he',hpos]

end RegularCapacity.GridGame
end
