import RegularCapacity.Mesh.Mixing
import RegularCapacity.Initialization.Projection
import RegularCapacity.Projection.Constraints
import RegularCapacity.Canonical.Paths

/-!
# Orthogonal increments with the initial mean included in the first component
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GridGame

open MeasureTheory Filter Topology Set
open Mesh Projection
open scoped Real InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {n i j : ℕ} {t : ℕ → ℝ} {a b : ℝ}

/-- At index zero we use the zero projection. Positive times give the
ordinary conditional projections, so the first increment includes the mean. -/
structure Ladder (n : ℕ) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  view : ℕ → H →L[ℝ] H
  first : ∀ X, view 0 X = 0
  last : ∀ X, view n X = X
  adj : ∀ i X Y, ⟪view i X,Y⟫_ℝ = ⟪X,view i Y⟫_ℝ
  tower : ∀ i j X, view i (view j X) = view (min i j) X

def Ladder.of_spaces (S : ℕ → Submodule ℝ H) [∀ i, (S i).HasOrthogonalProjection]
    (h : Monotone S) (h0 : S 0 = ⊥) (hn : S n = ⊤) : Ladder n H where
  view i := (S i).starProjection
  first X := by
    have hi := (S 0).starProjection_apply_mem X
    exact (Submodule.mem_bot ℝ).mp (h0.le hi)
  last X := Submodule.starProjection_eq_self_iff.mpr (by rw [hn];trivial)
  adj i := (S i).inner_starProjection_left_eq_right
  tower i j X := by
    rcases le_total i j with hij|hji
    · rw [min_eq_left hij]
      exact Initialization.sampled_past (S := S i) (T := S i) (W := S j)
        le_rfl (h hij) (fun Y _ => (S i).starProjection_apply_mem Y) X
    rw [min_eq_right hji]
    exact Submodule.starProjection_eq_self_iff.mpr (h hji ((S j).starProjection_apply_mem X))

namespace Ladder
variable (F : Ladder n H)

def step (i : ℕ) := F.view (i+1) - F.view i
def piece (i : Fin n) := F.step i
def sizes (X : H) (i : Fin n) := ‖F.piece i X‖

theorem difference (i : ℕ) (X : H) : F.step i X = F.view (i+1) X - F.view i X := rfl

theorem future {i j : ℕ} (h : i ≤ j) (X : H) : F.view i (F.step j X) = 0 := by
  rw [difference,map_sub,F.tower,F.tower,min_eq_left h,min_eq_left (Nat.le_succ_of_le h),sub_self]

theorem past {i j : ℕ} (h : j < i) (X : H) : F.view i (F.step j X) = F.step j X := by
  rw [difference,map_sub,F.tower,F.tower,min_eq_right h,min_eq_right h.le]

theorem comp (i j : Fin n) (X : H) :
    F.piece i (F.piece j X) = if i = j then F.piece i X else 0 := by
  unfold piece
  rw [difference F i.val (F.step j X)]
  rcases lt_trichotomy i j with h|rfl|h
  · rw [ite_eq_right h.ne,F.future h,F.future h.le,sub_self]
  · rw [ite_eq_left rfl,F.past (Nat.lt_succ_self i.val),F.future le_rfl,sub_zero]
  rw [ite_eq_right h.ne',F.past h,F.past (Nat.lt_succ_of_lt h),sub_self]

theorem swap (i : Fin n) (X Y : H) : ⟪F.piece i X,Y⟫_ℝ = ⟪X,F.piece i Y⟫_ℝ := by
  simp only [piece,difference,inner_sub_left,inner_sub_right,F.adj]

theorem decompose (X : H) : ∑ i, F.piece i X = X := by
  change (∑ i : Fin n, F.step i.val X) = X
  rw [Fin.sum_univ_eq_sum_range (fun i => F.step i X)]
  simp only [difference]
  rw [Finset.sum_range_sub (fun i => F.view i X),F.last,F.first,sub_zero]

theorem pairing (X Y : H) : ⟪X,Y⟫_ℝ = ∑ i, ⟪F.piece i X,F.piece i Y⟫_ℝ := by
  calc
    _ = ⟪∑ i, F.piece i X,Y⟫_ℝ := by rw [F.decompose]
    _ = _ := by
      rw [sum_inner]
      exact Finset.sum_congr rfl fun i _ => by
        rw [← F.swap,F.comp,ite_eq_left rfl]

theorem parseval (X : H) : ‖X‖^2 = ∑ i, F.sizes X i ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq,sizes] using F.pairing X X

theorem scale (X : H) (hb : 0 ≤ b) :
    F.sizes (b • X) = b • F.sizes X := by
  ext i
  simp [sizes,norm_smul,Real.norm_of_nonneg hb]

end Ladder

end RegularCapacity.GridGame
end

/-!
# Combining orthogonal blocks under the joint column budget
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

def Admissible (F : Ladder n H) (t : ℕ → ℝ) : Set H :=
  {X | F.sizes X ∈ body n t}

theorem sizes_cont : Continuous F.sizes := by
  apply continuous_pi
  exact fun i => (F.piece i).continuous.norm

theorem closed (ht : Times n t) : IsClosed (Admissible F t) :=
  (compact_body ht).isClosed.preimage (sizes_cont F)

theorem convex (t : ℕ → ℝ) : Convex ℝ (Admissible F t) := by
  intro X hX Y hY a b ha hb he
  refine down (convex_body n t (show F.sizes X ∈ body n t from hX)
    (show F.sizes Y ∈ body n t from hY) ha hb he) fun i => ⟨norm_nonneg _,?_⟩
  rw [Ladder.sizes,map_add,map_smul,map_smul]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb]
  exact le_rfl

theorem empty_vector (ht : Times n t) : (0 : Fin n → ℝ) ∈ body n t :=
  contains_zero ht Canonical.maximum.1.2.choose_spec.1

theorem zero (ht : Times n t) :
    (0:H) ∈ Admissible F t := by
  have hz : F.sizes 0 = 0 := by ext; simp [Ladder.sizes]
  change F.sizes 0 ∈ body n t
  rw [hz]
  exact empty_vector ht

theorem vector_bound (hg : g ∈ body n t) : ∑ i, g i ^ 2 ≤ 1 := by
  obtain ⟨τ,L,hc,_⟩ := (show Early _ _ _ from hg)
  have hh := Tail.bound (B := savings n (pad g)) (t := τ)
    ⟨_,_,hc,fun _ _ => le_rfl⟩ (Nat.zero_le _)
  rw [savings,Initialization.total,Initialization.total,Finset.range_zero,Finset.sum_empty,
    sub_zero,hc.start,sub_zero,← Fin.sum_univ_eq_sum_range] at hh
  have he (i : Fin n) : pad g ↑i = g i := pad_eq g i.isLt
  simpa only [he] using hh

theorem bounded (hX : X ∈ Admissible F t) : ‖X‖^2 ≤ 1 :=
  (F.parseval X).trans_le (vector_bound hX)

def price {n : ℕ} (w g : Fin n → ℝ) := ∑ i, w i * g i

theorem pairing_le (X Y : H) :
    ⟪X,Y⟫_ℝ ≤ price (F.sizes X) (F.sizes Y) := by
  rw [F.pairing]
  exact Finset.sum_le_sum fun i _ =>
    (le_abs_self _).trans (abs_real_inner_le_norm _ _)

def align (F : Ladder n H) (X : H) (g : Fin n → ℝ) : H :=
  ∑ i, (g i / F.sizes X i) • F.piece i X

theorem aligned_piece (X : H) (g : Fin n → ℝ) (i : Fin n) :
    F.piece i (align F X g) = (g i / F.sizes X i) • F.piece i X := by
  rw [align,map_sum]
  simp only [map_smul,F.comp]
  rw [Finset.sum_eq_single i]
  · rw [ite_eq_left rfl]
  · intro j _ hj
    rw [ite_eq_right (Ne.symm hj),smul_zero]
  simp

theorem aligned_size (X : H) (hg : g ∈ body n t) : align F X g ∈ Admissible F t := by
  refine down hg (fun i => ⟨norm_nonneg _,?_⟩)
  rw [Ladder.sizes,aligned_piece,norm_smul,Real.norm_of_nonneg (div_nonneg
    (mem_body hg i).1 (show 0 ≤ F.sizes X i from norm_nonneg _))]
  change g i / F.sizes X i * F.sizes X i ≤ g i
  by_cases h : F.sizes X i = 0
  · rw [h,div_zero,zero_mul];exact (mem_body hg i).1
  exact (div_mul_cancel₀ _ h).le

theorem aligned_price (X : H) (g : Fin n → ℝ) :
    ⟪X,align F X g⟫_ℝ = price (F.sizes X) g := by
  rw [F.pairing,price]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [aligned_piece,real_inner_smul_right,real_inner_self_eq_norm_sq]
  change g i / F.sizes X i * F.sizes X i ^ 2 = _
  by_cases h : F.sizes X i = 0
  · simp [h]
  field_simp

def support (t : ℕ → ℝ) (w : Fin n → ℝ) := sSup (price w '' body n t)

theorem realizes (ht : Times n t) (w : Fin n → ℝ) :
    ∃ g ∈ body n t, price w g = support t w ∧ ∀ h ∈ body n t, price w h ≤ price w g := by
  have hc : Continuous (price w) := by unfold price;fun_prop
  obtain ⟨g,hg,he⟩ := (compact_body ht).exists_isMaxOn ⟨_,empty_vector ht⟩ hc.continuousOn
  refine ⟨g,hg,?_,fun _ h => he h⟩
  have hs : IsGreatest (price w '' body n t) (price w g) :=
    ⟨⟨g,hg,rfl⟩,forall_mem_image.mpr fun _ hx => he hx⟩
  exact hs.csSup_eq.symm

end RegularCapacity.GridGame
end
