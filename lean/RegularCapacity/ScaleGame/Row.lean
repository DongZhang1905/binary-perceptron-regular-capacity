import RegularCapacity.ScaleGame.Cells

/-!
# Comparing one approximate row with an arbitrary common competitor
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.ScaleGame

open MeasureTheory Filter Topology Set
open GridGame Mesh Truncated
open scoped Real InnerProductSpace
variable {n : ℕ} {t : ℕ → ℝ} {b D ε h ζ L : ℝ}
  {S R W V E G A C : Fin n → ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  (F : Ladder n (Lp ℝ 2 μ)) {X Y Z U : Lp ℝ 2 μ}

structure Setting (ε D h : ℝ) : Prop where
  pos : 0 < ε
  small : ε ≤ 1
  large : 1 ≤ D
  part : h ∈ Ioc (0:ℝ) (1/2)
  short : h*D ≤ ε
  curvature : h*D^2 ≤ ε^2/2

def Components (F : Ladder n (Lp ℝ 2 μ)) (Z : Lp ℝ 2 μ) (L D : ℝ) :=
  ∀ Y ∈ Box μ L, ∀ i, F.sizes (Y-Z) i ∈ Icc (0:ℝ) D

theorem components (hL : 0 ≤ L) (hz : ‖Z‖ ≤ 3) : Components F Z L (L+3) := by
  intro Y hY i
  have h : ‖Y‖ ≤ L := by
    have hh := box_bound hY
    rw [Lp.norm_const _ _ _ (by norm_num),probReal_univ,Real.one_rpow,
      mul_one,Real.norm_of_nonneg hL] at hh
    exact (sq_le_sq₀ (norm_nonneg Y) hL).mp hh
  exact ⟨norm_nonneg _,(Truncated.small F _ _).trans
    ((norm_sub_le Y Z).trans (add_le_add h hz))⟩

/-- The two one-sided consequences needed from the row linear program.
The same projected row must work in every coordinate. -/
structure Row (F : Ladder n (Lp ℝ 2 μ)) (Z : Lp ℝ 2 μ) (L ε h : ℝ)
    (S W E : Fin n → ℝ) : Prop where
  approximate : ∃ Y ∈ Box μ L, ∀ i, F.sizes (Y-Z) i ^ 2 ≤ E i+h*ε^2/4
  minimum : ∀ U ∈ Box μ L, W ⬝ᵥ heights S E ≤
    W ⬝ᵥ heights S (squares (F.sizes (U-Z))) + h*ε/2

structure Column (t : ℕ → ℝ) (ε : ℝ) (W G : Fin n → ℝ) : Prop where
  dominate : ∃ g ∈ body n t, ∀ i, G i ≤ g i + ε
  support : GridGame.support t W ≤ W ⬝ᵥ G + ε

omit [IsProbabilityMeasure μ] in
theorem interpolate (X Y Z : Lp ℝ 2 μ) (hh : h ∈ Ioc (0:ℝ) (1/2)) (i : Fin n) :
    F.sizes ((1-h) • Y+h • X-Z) i ≤ (1-h)*F.sizes (Y-Z) i+h*F.sizes (X-Z) i := by
  have he : (1-h) • Y+h • X-Z = (1-h) • (Y-Z)+h • (X-Z) := by module
  rw [he,Ladder.sizes,map_add]
  exact (norm_add_le _ _).trans_eq (by rw [map_smul,map_smul,norm_smul,norm_smul,
    Real.norm_of_nonneg (show 0 ≤ 1-h by linarith [hh.2]),Real.norm_of_nonneg hh.1.le];rfl)

theorem compare_row (hp : Setting ε D h) (hd : Components F Z L D)
    (hs : S ∈ scales n ε D) (hr : R ∈ scales n ε D) (hw : W ∈ simplex n)
    (hrow : Row F Z L ε h S W E) (hx : X ∈ Box μ L) :
    W ⬝ᵥ heights S E - W ⬝ᵥ heights R (squares (F.sizes (X-Z))) ≤
      slopes S W E ⬝ᵥ (S-R) + ε := by
  obtain ⟨Y,hy,hcost⟩ := hrow.approximate
  have hu : (1-h) • Y+h • X ∈ Box μ L :=
    (box_convex L) hy hx (by linarith [hp.part.2]) hp.part.1.le (by ring)
  exact tangent_sum hp.pos hs hr hw (hd Y hy) (hd X hx) hp.part hp.short hp.curvature
    (fun _ => norm_nonneg _) (interpolate F X Y Z hp.part) hcost (hrow.minimum _ hu)

end RegularCapacity.ScaleGame
end

/-!
# A single scale comparator and a single weight comparator for the whole sequence
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.ScaleGame

open MeasureTheory Filter Topology Set
open GridGame Mesh Truncated
open scoped Real InnerProductSpace
variable {n : ℕ} {t : ℕ → ℝ} {b D ε h ζ L : ℝ}
  {S R W V E G A C : Fin n → ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  (F : Ladder n (Lp ℝ 2 μ)) {X Y Z U : Lp ℝ 2 μ}

theorem lower_test (ht : Times n t) (hb : b ∈ Icc (0:ℝ) 2) (hL : 0 ≤ L)
    (hp : Setting ε D h) (Z : Lp ℝ 2 μ) :
    ∃ V ∈ simplex n, ∀ S ∈ scales n ε D, ∀ W E G,
      Row F Z L ε h S W E → Column t ε W G →
      Θ F t Z b L ≤ V ⬝ᵥ costVector b S E G + 3*ε := by
  obtain ⟨V,hv,he⟩ := (attained F ht Z hb.1 hL).1
  refine ⟨V,hv,?_⟩
  intro S hs W E G hrow hcol
  obtain ⟨Y,hy,ha⟩ := hrow.approximate
  obtain ⟨g,hg,hu⟩ := hcol.dominate
  have hz : h*ε^2/4 ≤ 2*ε^2 := by
    linarith only [sq_nonneg ε,mul_le_mul_of_nonneg_right hp.part.2 (sq_nonneg ε)]
  have hr : Truncated.R F Z L V ≤ V ⬝ᵥ heights S E + ε :=
    le_trans (R_le F Z hv.1 hy) (compare hv fun i => cost hp.pos (hs i).1 (ha i) hz)
  have hG : V ⬝ᵥ G ≤ GridGame.support t V + ε :=
    (compare hv hu).trans (add_le_add (support_bound ht V hg) le_rfl)
  rw [← he,Truncated.score,costVector,dotProduct_sub,dotProduct_smul,smul_eq_mul]
  linarith only [hG,mul_le_mul_of_nonneg_left hr hb.1,mul_le_mul_of_nonneg_right hb.2 hp.pos.le]

theorem upper_test (ht : Times n t) (hb : b ∈ Icc (0:ℝ) 2) (hL : 0 ≤ L)
    (hp : Setting ε D h) (hd : Components F Z L D) :
    ∃ R ∈ scales n ε D, ∀ S ∈ scales n ε D, ∀ W ∈ simplex n, ∀ E G,
      Row F Z L ε h S W E → Column t ε W G →
      W ⬝ᵥ costVector b S E G ≤ Θ F t Z b L + (b • slopes S W E) ⬝ᵥ (S-R) + 5*ε := by
  obtain ⟨g,hg,X,hx,hg'⟩ := (Truncated.common F ht (Z := Z) hb.1 hL).mp le_rfl
  let A := F.sizes (X-Z)
  have hr : raised ε A ∈ scales n ε D :=
    fun i => ⟨le_max_left _ _,max_le (hp.small.trans hp.large) (hd X hx i).2⟩
  refine ⟨_,hr,?_⟩
  intro S hs W hw E G hrow hcol
  have hu := compare_row F hp hd hs hr hw hrow hx
  have hh := at_comparator hp.pos (A := A) (fun _ => norm_nonneg _) hw
  have hr' : b*(W ⬝ᵥ A) ≤ W ⬝ᵥ g + Θ F t Z b L := by
    rw [← smul_eq_mul,← dotProduct_smul]
    exact compare hw hg'
  have hl : W ⬝ᵥ g ≤ W ⬝ᵥ G + ε := (support_bound ht W hg).trans hcol.support
  rw [costVector,dotProduct_sub,dotProduct_smul,smul_dotProduct,smul_eq_mul,smul_eq_mul]
  linarith only [hl,hr',mul_le_mul_of_nonneg_left hu hb.1,mul_le_mul_of_nonneg_left hh hb.1,
    mul_le_mul_of_nonneg_right hb.2 hp.pos.le]

end RegularCapacity.ScaleGame
end
