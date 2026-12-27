import RegularCapacity.GridGame.Ladder
import RegularCapacity.GridGame.Positive

/-!
# Suffix costs as squared prediction errors
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GridGame

open MeasureTheory Filter Topology Set
open Mesh Projection
open scoped Real InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {n i j : ℕ} {t : ℕ → ℝ} {a b : ℝ}
variable (F : Ladder n H) {X Y : H} {g w : Fin n → ℝ}

namespace Ladder

def risk (F : Ladder n H) (X : H) (i : ℕ) := ‖X-F.view i X‖^2

theorem full_risk (X : H) : F.risk X 0 = ‖X‖^2 := by rw [risk,F.first,sub_zero]

theorem no_risk (X : H) : F.risk X n = 0 := by simp [risk,F.last]

theorem orthogonal (h : i ≤ j) (X : H) :
    ⟪X-F.view j X,F.view i X⟫_ℝ = 0 := by
  rw [inner_sub_left,F.adj,F.tower,min_eq_right h,sub_self]

theorem pythagoras (h : i ≤ j) (X : H) :
    F.risk X i = F.risk X j + ‖F.view j X-F.view i X‖^2 := by
  have he : X-F.view i X = X-F.view j X + (F.view j X-F.view i X) := by abel
  rw [risk,risk,he,norm_add_sq_real,inner_sub_right,F.orthogonal le_rfl,
    F.orthogonal h,sub_zero,mul_zero,add_zero]

theorem antitone (X : H) : Antitone (F.risk X) := by
  intro i j hij
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans_eq (F.pythagoras hij X).symm

theorem risk_drop (X : H) (i : ℕ) : F.risk X i - F.risk X (i+1) = ‖F.step i X‖^2 := by
  rw [F.pythagoras (Nat.le_succ i),add_sub_cancel_left,difference]

theorem risk_grid (ht : Times n t) (ha : 0 ≤ a) (X : H) :
    Retiming.Grid (fun i => a * F.risk X i) t n where
  positive := ht.positive
  start := ht.start
  finish := ht.finish
  ordered := ht.ordered
  costs _ _ h _ := mul_le_mul_of_nonneg_left (F.antitone X h) ha
  terminal := by rw [F.no_risk,mul_zero]

theorem cells_iff (ht : Times n t) (ha : 0 ≤ a) (X : H) :
    Tail n t (fun i => a * F.risk X i) ↔ (√a) • X ∈ Admissible F t := by
  have hb (i : ℕ) (_ : i < n) :
      a * F.risk X i - a * F.risk X (i+1) = a * ‖F.step i X‖^2 := by
    rw [← mul_sub,F.risk_drop]
  change _ ↔ F.sizes _ ∈ body n t
  rw [F.scale X (Real.sqrt_nonneg _)]
  exact body_norm (u := fun i => ‖F.step i X‖) (F.risk_grid ht ha X) ha
    (fun _ _ => norm_nonneg _) hb

end Ladder

theorem support_bound (ht : Times n t) (w : Fin n → ℝ) (hg : g ∈ body n t) :
    price w g ≤ support t w := by
  obtain ⟨x,_,he,hm⟩ := realizes ht w
  exact (hm g hg).trans_eq he

theorem inner_bound (ht : Times n t) (X : H) (hy : Y ∈ Admissible F t) :
    ⟪X,Y⟫_ℝ ≤ support t (F.sizes X) :=
  (pairing_le F X Y).trans (support_bound ht _ hy)

theorem attained (ht : Times n t) (X : H) :
    ∃ Y ∈ Admissible F t, ⟪X,Y⟫_ℝ = support t (F.sizes X) := by
  obtain ⟨g,hg,he,_⟩ := realizes ht (F.sizes X)
  exact ⟨_,aligned_size F X hg,(aligned_price F X g).trans he⟩

theorem convex_test (ht : Times n t) :
    ConvexOn ℝ Set.univ (fun X => support t (F.sizes X)) := by
  refine ⟨convex_univ,fun X _ Y _ a b ha hb _ => ?_⟩
  obtain ⟨V,hv,he⟩ := attained F ht (a • X + b • Y)
  dsimp only
  rw [← he,inner_add_left,real_inner_smul_left,real_inner_smul_left]
  exact add_le_add (mul_le_mul_of_nonneg_left (inner_bound F ht X hv) ha)
    (mul_le_mul_of_nonneg_left (inner_bound F ht Y hv) hb)

end RegularCapacity.GridGame
end

/-!
# An equivalent convex decision problem including zero load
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
variable (F : Ladder n (Lp ℝ 2 μ)) {w g : Fin n → ℝ}

/-- The original game compares suffix sums on the prescribed grid. -/
def Load (F : Ladder n (Lp ℝ 2 μ)) (t : ℕ → ℝ) (Z : Lp ℝ 2 μ) (a : ℝ) :=
  ∃ Y, Up Y ∧ Tail n t (fun i => a * F.risk (Y-Z) i)

/-- The scaled decision uses a nonnegative square root of the load. -/
def Feasible (F : Ladder n (Lp ℝ 2 μ)) (t : ℕ → ℝ) (Z : Lp ℝ 2 μ) (b : ℝ) :=
  b • Z ∈ cover (Admissible F t)

omit [IsFiniteMeasure μ] in
theorem early_iff (ht : Times n t) (ha : 0 ≤ a) :
    Load F t Z a ↔ ∃ Y, Up Y ∧ ∃ g ∈ body n t, ∀ i, √a * F.sizes (Y-Z) i ≤ g i := by
  unfold Load
  simp_rw [F.cells_iff ht ha,Admissible,mem_ofPred_eq,F.scale _ (Real.sqrt_nonneg _)]
  constructor
  · rintro ⟨Y,hy,h⟩
    exact ⟨Y,hy,_,h,fun _ => le_rfl⟩
  rintro ⟨Y,hy,g,hg,h⟩
  exact ⟨Y,hy,down hg (fun i => ⟨mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _),h i⟩)⟩

omit [IsFiniteMeasure μ] in
theorem row_iff (ht : Times n t) (hb : 0 ≤ b) :
    Feasible F t Z b ↔ ∃ Y, Up Y ∧ b • (Y-Z) ∈ Admissible F t := by
  constructor
  · rintro ⟨X,hx,h⟩
    rcases hb.eq_or_lt with he|hp
    · subst b
      exact ⟨0,up_zero,by rw [zero_smul];exact zero F ht⟩
    refine ⟨_,h.smul (inv_nonneg.mpr hb),?_⟩
    rw [smul_sub,smul_inv_smul₀ hp.ne',add_sub_cancel_left]
    exact hx
  rintro ⟨Y,hy,h⟩
  exact ⟨_,h,by rw [smul_sub,add_sub_cancel];exact hy.smul hb⟩

omit [IsFiniteMeasure μ] in
theorem load_iff (ht : Times n t) (ha : 0 ≤ a) :
    Load F t Z a ↔ Feasible F t Z √a := by
  simp only [Load,F.cells_iff ht ha,row_iff F ht (Real.sqrt_nonneg _)]

omit [IsFiniteMeasure μ] in
theorem sq_iff (ht : Times n t) (hb : 0 ≤ b) :
    Load F t Z (b^2) ↔ Feasible F t Z b := by
  rw [load_iff F ht (sq_nonneg _),Real.sqrt_sq hb]

omit [IsFiniteMeasure μ] in
theorem free (ht : Times n t) (Z : Lp ℝ 2 μ) : Feasible F t Z 0 := by
  exact ⟨0,zero F ht,by rw [zero_smul,add_zero];exact up_zero⟩

/-- A normalized positive test charges one unit to any correcting row. -/
def Tests (Z : Lp ℝ 2 μ) := {ξ | Up ξ ∧ -⟪Z,ξ⟫_ℝ = 1}

omit [IsFiniteMeasure μ] in
theorem normalize {ξ : Lp ℝ 2 μ} (hu : Up ξ) (hp : 0 < -⟪Z,ξ⟫_ℝ) :
    (-⟪Z,ξ⟫_ℝ)⁻¹ • ξ ∈ Tests Z := by
  refine ⟨hu.smul (inv_nonneg.mpr hp.le),?_⟩
  rw [real_inner_smul_right,← mul_neg,inv_mul_cancel₀ hp.ne']

theorem nonempty (hz : ¬Up Z) : (Tests Z).Nonempty := by
  by_contra hh
  apply hz
  apply dual_up
  intro ξ hu
  by_contra! h
  exact hh ⟨_,normalize hu (neg_pos.mpr h)⟩

omit [IsFiniteMeasure μ] in
theorem convex_tests (Z : Lp ℝ 2 μ) : Convex ℝ (Tests Z) := by
  intro X hx Y hy a b ha hb he
  refine ⟨(hx.1.smul ha).add (hy.1.smul hb),?_⟩
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,
    neg_add,← mul_neg,← mul_neg,hx.2,hy.2,mul_one,mul_one,he]

end RegularCapacity.GridGame
end
