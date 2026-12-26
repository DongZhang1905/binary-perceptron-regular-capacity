import RegularCapacity.Action.Local
import Mathlib.Analysis.LocallyConvex.Separation
import RegularCapacity.Projection.Nested
import RegularCapacity.Projection.Terminal

/-!
# Finite multipliers and strict approximate feasibility
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Action

open MeasureTheory Filter Topology Set
open Projection
open scoped InnerProductSpace
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

section Separation

variable [Fintype I] [DecidableEq I]
variable {f : H → I → ℝ}

def upperSet (f : H → I → ℝ) := {z : I → ℝ | ∃ x, ∀ i, f x i < z i}

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [DecidableEq I] in
theorem upper_open (f : H → I → ℝ) : IsOpen (upperSet f) := by
  rw [show upperSet f = ⋃ x, ⋂ i, {z : I → ℝ | f x i < z i} by
    ext z; simp only [upperSet,mem_ofPred_eq,mem_iUnion,mem_iInter]]
  exact isOpen_iUnion fun _ => isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const (continuous_apply i)

omit [Fintype I] [DecidableEq I] in
theorem upper_convex (hf : ∀ i, ConvexOn ℝ univ (fun x => f x i)) :
    Convex ℝ (upperSet f) := by
  rintro x ⟨X,hX⟩ y ⟨Y,hY⟩ a b ha hb hab
  refine ⟨a • X + b • Y,fun i => ?_⟩
  have ht := (hf i).2 (show X ∈ univ from trivial) (show Y ∈ univ from trivial) ha hb hab
  change f _ i ≤ a*f X i+b*f Y i at ht
  change f _ i < a*x i+b*y i
  rcases ha.eq_or_lt with h|h
  · subst a
    have hb' : 0 < b := by linarith
    exact ht.trans_lt (add_lt_add_of_le_of_lt (by simp) (mul_lt_mul_of_pos_left (hY _) hb'))
  exact ht.trans_lt (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hX i) h)
    (mul_le_mul_of_nonneg_left (hY i).le hb))

theorem dual_coordinates (g : StrongDual ℝ (I → ℝ)) (x : I → ℝ) :
    g x = ∑ i, g (Pi.single i 1) * x i := by
  have he : x = ∑ i, x i • Pi.single i (1:ℝ) := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply,mul_ite]
  calc
    g x = g (∑ i, x i • Pi.single i (1:ℝ)) := congrArg g he
    _ = _ := by simp only [map_sum,map_smul,smul_eq_mul,mul_comm]

omit [InnerProductSpace ℝ H] [Fintype I] in
theorem dual_nonneg (g : StrongDual ℝ (I → ℝ)) {ε : ℝ}
    (hg : ∀ z ∈ upperSet f, g (fun _ => ε) < g z) (i : I) :
    0 ≤ g (Pi.single i 1) := by
  let z := fun j => f 0 j + 1
  let x := fun _ : I => ε
  have hz : z ∈ upperSet f := ⟨0,fun _ => lt_add_one _⟩
  have hpos : 0 < g z - g x := sub_pos.mpr (hg z hz)
  by_contra! h
  let t := (g z - g x)/(-g (Pi.single i 1))
  have ht : 0 < t := div_pos hpos (neg_pos.mpr h)
  have hm : z + t • Pi.single i (1:ℝ) ∈ upperSet f := by
    refine ⟨0,fun j => (lt_add_one _).trans_le (le_add_of_nonneg_right ?_)⟩
    change 0 ≤ t * (Pi.single i (1:ℝ) : I → ℝ) j
    exact mul_nonneg ht.le (by simp [Pi.single_apply]; split <;> norm_num)
  have hh : g x < g (z + t • Pi.single i (1:ℝ)) := hg _ hm
  rw [map_add,map_smul,smul_eq_mul] at hh
  have he : t * (-g (Pi.single i 1)) = g z - g x := div_mul_cancel₀ _ (neg_pos.mpr h).ne'
  linarith only [hh,he]

theorem finite_feasible (hf : ∀ i, ConvexOn ℝ univ (fun x => f x i))
    (hw : ∀ w : I → ℝ, 0 ≤ w → ∀ δ : ℝ, 0 < δ → ∃ x, ∑ i, w i * f x i ≤ δ)
    {ε : ℝ} (hε : 0 < ε) : ∃ x, ∀ i, f x i < ε := by
  by_contra h
  obtain ⟨g,hg⟩ := geometric_hahn_banach_point_open (upper_convex hf) (upper_open f)
    (show (fun _ => ε) ∉ upperSet f from h)
  let w (i : I) := g (Pi.single i 1)
  have hn : 0 ≤ w := dual_nonneg g hg
  have hp : 0 < ∑ i, w i := by
    by_contra! h'
    have he := le_antisymm h' (Finset.sum_nonneg fun i _ => hn i)
    have hz (i) : w i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hn i)).1 he i (Finset.mem_univ _)
    have hl := hg _ (show (fun i => f 0 i+1) ∈ upperSet f from ⟨0,fun _ => lt_add_one _⟩)
    rw [dual_coordinates,dual_coordinates g (fun i => f 0 i+1)] at hl
    change (∑ i, w i * ε) < ∑ i, w i * (f 0 i + 1) at hl
    simp [hz] at hl
  obtain ⟨x,hx⟩ := hw w hn _ (mul_pos hp (half_pos hε))
  have hl := hg _ (show (fun i => f x i+ε/2) ∈ upperSet f from
    ⟨x,fun _ => lt_add_of_pos_right _ (half_pos hε)⟩)
  rw [dual_coordinates,dual_coordinates g (fun i => f x i+ε/2)] at hl
  change (∑ i, w i * ε) < ∑ i, w i * (f x i + ε/2) at hl
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul] at hl
  linarith only [hl,hx]

end Separation

end RegularCapacity.Action
end

/-!
# Nearest points for arbitrary directed families
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Action

open MeasureTheory Filter Topology Set
open Projection
open scoped InnerProductSpace
variable {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [SemilatticeSup J] [Nonempty J]

theorem directed_limit {S : J → Set H} {B : ℝ}
    (hc : ∀ n, IsClosed (S n)) (hv : ∀ n, Convex ℝ (S n))
    (hs : Antitone S) (hb : ∀ n, ∃ x ∈ S n, ‖x‖^2 ≤ B) :
    ∃ x, ∀ n, x ∈ S n := by
  have hn (n : J) : (S n).Nonempty := (hb n).imp (fun _ h => h.1)
  choose x hx hmin using fun n => nearest_zero (hn n) (hc n) (hv n)
  let u := fun n => ‖x n‖^2
  have hgap {i j} (hij : i ≤ j) : dist (x j) (x i)^2 ≤ u j-u i := by
    rw [dist_eq_norm]
    exact hmin i _ (hs hij (hx j))
  have hm : Monotone u := fun i j hij =>
    sub_nonneg.mp ((sq_nonneg _).trans (hgap hij))
  have hu : BddAbove (Set.range u) := by
    refine ⟨B,Set.forall_mem_range.mpr ?_⟩
    intro n
    obtain ⟨y,hy,hy'⟩ := hb n
    exact (sub_nonneg.mp ((sq_nonneg _).trans (hmin n y hy))).trans hy'
  have ht := (tendsto_atTop_ciSup hm hu).cauchySeq
  have hcc : CauchySeq x := by
    rw [Metric.cauchySeq_iff]
    intro ε he
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp ht ((ε/2)^2) (sq_pos_of_pos (half_pos he))
    have haux {i j} (hi : N ≤ i) (hj : N ≤ j) (hij : i ≤ j) :
        dist (x j) (x i) < ε/2 := by
      have h := hN j hj i hi
      rw [Real.dist_eq] at h
      exact (sq_lt_sq₀ dist_nonneg (half_pos he).le).mp
        ((hgap hij).trans_lt ((le_abs_self _).trans_lt h))
    refine ⟨N,?_⟩
    intro i hi j hj
    have h₁ := haux hi (hi.trans (le_sup_left : i ≤ i ⊔ j)) le_sup_left
    have h₂ := haux hj (hj.trans (le_sup_right : j ≤ i ⊔ j)) le_sup_right
    rw [dist_comm] at h₁
    exact (dist_triangle _ (x (i ⊔ j)) _).trans_lt
      ((add_lt_add h₁ h₂).trans_eq (add_halves _))
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete hcc
  exact ⟨y,fun n => (hc n).mem_of_tendsto hy
    ((eventually_ge_atTop n).mono fun i hi => hs hi (hx i))⟩

end RegularCapacity.Action
end

/-!
# Finite tests for the terminal correction
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Action

open MeasureTheory Filter Topology Set
open Projection Spectral
open scoped InnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
variable {a A : ℝ} {tail : ℝ → ℝ} {Z : Lp ℝ 2 μ} {F : Past (Lp ℝ 2 μ)}

abbrev Checkpoint := Icc (0:ℝ) 1

def Weighted (F : Past (Lp ℝ 2 μ)) (Z : Lp ℝ 2 μ) (a A : ℝ) (tail : ℝ → ℝ) :=
  ∀ (s : Finset Checkpoint) (l : Checkpoint → ℝ), (∀ i ∈ s, 0 ≤ l i) →
    ∀ w : ℝ, 0 < w → ∀ M : ℝ, 0 ≤ M → ∀ δ : ℝ, 0 < δ → ∃ D,
      a*(w*‖D‖^2 + ∑ i ∈ s, l i*‖F.residual i D‖^2 + M*deficit (Z+D)) ≤
      w*A + ∑ i ∈ s, l i*tail i + δ

def gap (F : Past (Lp ℝ 2 μ)) (Z : Lp ℝ 2 μ) (a A : ℝ) (tail : ℝ → ℝ)
    (s : Finset Checkpoint) (D : Lp ℝ 2 μ) : Option (Option s) → ℝ
  | none => a*‖D‖^2-A
  | some none => a*deficit (Z+D)
  | some (some i) => a*‖F.residual (i.val : ℝ) D‖^2-tail i.val

theorem deficit_convex (Z : Lp ℝ 2 μ) :
    ConvexOn ℝ univ (fun D => deficit (Z+D)) := by
  refine ⟨convex_univ,?_⟩
  intro X _ Y _ u v hu hv hs
  obtain ⟨ξ,hξ,he⟩ := deficit_attained (Z+(u • X+v • Y))
  have hm : Z+(u • X+v • Y) = u • (Z+X)+v • (Z+Y) := by
    rw [smul_add,smul_add,add_add_add_comm,← add_smul,hs,one_smul]
  dsimp only
  rw [← he,hm,inner_add_left,real_inner_smul_left,real_inner_smul_left,smul_eq_mul,smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left (deficit_bound (Z+X) hξ) hu,
    mul_le_mul_of_nonneg_left (deficit_bound (Z+Y) hξ) hv]

theorem cost_convex {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : H → H} (hT : ∀ (u v : ℝ) (X Y : H), T (u • X+v • Y) = u • T X+v • T Y)
    (ha : 0 ≤ a) (b : ℝ) : ConvexOn ℝ univ (fun x => a*‖T x‖^2-b) := by
  refine ⟨convex_univ,?_⟩
  intro X _ Y _ u v hu hv hs
  have hh : ‖u • T X+v • T Y‖^2 ≤ u*‖T X‖^2+v*‖T Y‖^2 := by
    have h := norm_add_le (u • T X) (v • T Y)
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hu,abs_of_nonneg hv] at h
    apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    linarith only [mul_nonneg (mul_nonneg hu hv) (sq_nonneg (‖T X‖-‖T Y‖)),
      congrArg (fun t => t*(u*‖T X‖^2+v*‖T Y‖^2)) hs]
  dsimp only
  rw [hT,smul_eq_mul,smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left hh ha,congrArg (fun t => t*b) hs]

theorem gap_convex (F : Past (Lp ℝ 2 μ)) (Z : Lp ℝ 2 μ) (ha : 0 ≤ a)
    (A : ℝ) (tail : ℝ → ℝ) (s : Finset Checkpoint) (i : Option (Option s)) :
    ConvexOn ℝ univ (fun D => gap F Z a A tail s D i) := by
  rcases i with _|(_|i)
  · exact cost_convex (T := id) (fun _ _ _ _ => rfl) ha A
  · exact (deficit_convex Z).smul ha
  · refine cost_convex (T := F.residual (i.val : ℝ)) ?_ ha _
    intro u v X Y
    simp only [Past.residual,Past.predict,map_add,map_smul,smul_sub]
    abel

end RegularCapacity.Action
end
