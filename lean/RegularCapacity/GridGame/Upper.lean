import RegularCapacity.GridGame.Dual
import RegularCapacity.Remaining.Bound
import RegularCapacity.Sampling.History

/-!
# Grid loads, the half-square lower bound, and restriction of a feasible path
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

omit [IsFiniteMeasure μ] in
theorem half (hs : Remaining.Standard Z) (hy : Up Y) : 1/2 ≤ ‖Y-Z‖^2 := by
  refine Remaining.correction_lower hs ?_
  filter_upwards [hy,Lp.coeFn_sub Y Z] with ω h h'
  rw [h',Pi.sub_apply,add_sub_cancel]
  exact h

omit [IsFiniteMeasure μ] in
theorem not_up (hs : Remaining.Standard Z) : ¬Up Z := by
  intro hz
  have h := half hs hz
  norm_num at h

theorem exists_load (ht : Times n t) (hz : ¬Up Z) :
    0 ≤ capacity F t Z ∧ Load F t Z (capacity F t Z) := by
  rw [value F ht hz]
  exact (max_load F ht hz).1

omit [IsFiniteMeasure μ] in
theorem two (ht : Times n t) (hs : Remaining.Standard Z) (ha : 0 ≤ a) (h : Load F t Z a) :
    a ≤ 2 := by
  obtain ⟨Y,hy,hY⟩ := h
  have h₀ := hY.bound (Nat.zero_le _)
  rw [F.full_risk,ht.start,sub_zero] at h₀
  linarith only [(mul_le_mul_of_nonneg_left (half hs hy) ha).trans h₀]

theorem bounded_load (ht : Times n t) (hs : Remaining.Standard Z) :
    capacity F t Z ≤ 2 :=
  two F ht hs (exists_load F ht (not_up hs)).1 (exists_load F ht (not_up hs)).2

omit [IsFiniteMeasure μ] in
theorem on_path (ht : Times n t) :
    Load F t Z a ↔ ∃ D, Up (Z+D) ∧ ∃ P : Columns.Path, Columns.Full P ∧
      ∀ i ≤ n, a * F.risk D i ≤ capacityAt P.h (t i) := by
  simp only [Load,budget_iff ht,Budget]
  constructor
  · rintro ⟨Y,hY,h⟩
    exact ⟨Y-Z,by rwa [add_sub_cancel],h⟩
  rintro ⟨D,hD,h⟩
  exact ⟨_,hD,by rwa [add_sub_cancel_left]⟩

variable {m : ℕ} {s : ℕ → ℝ} (G : Ladder m (Lp ℝ 2 μ))

omit [IsFiniteMeasure μ] in
theorem restrict_load (ht : Times n t) (hs : Times m s)
    (he : ∀ i, 0 < i → i < n → ∃ j ≤ m, t i = s j ∧ F.view i = G.view j)
    (h : Load G s Z a) : Load F t Z a := by
  obtain ⟨D,hD,P,hP,h⟩ := (on_path G hs).mp h
  refine (on_path F ht).mpr ⟨D,hD,P,hP,fun i hi => ?_⟩
  rcases (Nat.zero_le i).eq_or_lt with rfl|hp
  · simpa only [F.full_risk,G.full_risk,ht.start,hs.start] using h 0 (Nat.zero_le _)
  rcases hi.eq_or_lt with rfl|hi
  · simpa only [F.no_risk,G.no_risk,ht.finish,hs.finish] using h m le_rfl
  obtain ⟨j,hj,hts,heq⟩ := he i hp hi
  rw [Ladder.risk,hts,heq]
  exact h j hj

theorem restrict_capacity (ht : Times n t) (hs : Times m s)
    (he : ∀ i, 0 < i → i < n → ∃ j ≤ m, t i = s j ∧ F.view i = G.view j) (hz : ¬Up Z) :
    capacity G s Z ≤ capacity F t Z := by
  obtain ⟨ha,h⟩ := exists_load G hs hz
  exact (capacity_iff F ht hz ha).mpr (restrict_load F G ht hs he h)

end RegularCapacity.GridGame
end

/-!
# Truncating a family of observation spaces at a finite horizon
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GridGame

open MeasureTheory Filter Topology Set
open Mesh Projection
open scoped Real InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {n i j : ℕ} {t : ℕ → ℝ} {a b : ℝ}
variable {S : ℕ → Submodule ℝ H} [∀ i, (S i).HasOrthogonalProjection] {U : Past H}

def trunc (n : ℕ) (S : ℕ → Submodule ℝ H) (i : ℕ) :=
  if i = 0 then (⊥ : Submodule ℝ H) else if i < n then S i else ⊤

instance trunc_proj (i : ℕ) : (trunc n S i).HasOrthogonalProjection := by
  unfold trunc
  split_ifs <;> infer_instance

omit [∀ i, (S i).HasOrthogonalProjection] in
theorem trunc_mono (hm : ∀ i j, i ≤ j → j ≤ n → S i ≤ S j) : Monotone (trunc n S) := by
  intro i j h
  rcases (Nat.zero_le i).eq_or_lt with rfl|hi
  · simp [trunc]
  have hj := hi.trans_le h
  by_cases h' : j < n
  · simpa only [trunc,ite_eq_right hi.ne',ite_eq_right hj.ne',ite_eq_left h',
      ite_eq_left (h.trans_lt h')] using hm i j h h'.le
  simp [trunc,hj.ne',h']

def ladder (hn : 0 < n) (hm : ∀ i j, i ≤ j → j ≤ n → S i ≤ S j) :=
  Ladder.of_spaces (n := n) (trunc n S) (trunc_mono hm)
    (by simp [trunc]) (by simp [trunc,hn.ne'])

theorem middle (hn : 0 < n) (hm : ∀ i j, i ≤ j → j ≤ n → S i ≤ S j)
    (hi : 0 < i) (hin : i < n) : (ladder hn hm).view i = (S i).starProjection := by
  have he : trunc n S i = S i := by simp [trunc,hi.ne',hin]
  change (trunc n S i).starProjection = _
  congr

def sampled (U : Past H) (ht : Times n t) : Ladder n H :=
  ladder (S := fun i => U.space (t i)) ht.positive
    (fun i j hij hj => U.increasing (ht.ordered i j hij hj))

theorem at_node (ht : Times n t) (hi : 0 < i) (hin : i < n) :
    (sampled U ht).view i = (U.space (t i)).starProjection :=
  middle (S := fun i => U.space (t i)) ht.positive
    (fun i j hij hj => U.increasing (ht.ordered i j hij hj)) hi hin

theorem node_error (ht : Times n t) (hi : 0 < i) (hin : i < n) (X : H) :
    (sampled U ht).risk X i = ‖U.residual (t i) X‖^2 := by
  rw [Ladder.risk,at_node ht hi hin]
  rfl

end RegularCapacity.GridGame
end

/-!
# The Brownian grid relaxation and monotonicity under refinement
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GridGame

open MeasureTheory Filter Topology Set
open Mesh Projection Canonical
open scoped Real InnerProductSpace
variable {n i j m : ℕ} {t s : ℕ → ℝ} {a b : ℝ}
  {D X Y : Action.L2}

def grid (ht : Times n t) := sampled Action.prior ht

def A (ht : Times n t) := capacity (grid ht) t Z

theorem standard_observation : Remaining.Standard Z :=
  RegularCapacity.Positive.standard observations (RegularCapacity.Positive.endpoint_ae _)

theorem signed : ¬Up Z := not_up standard_observation

theorem bound (ht : Times n t) : A ht ≤ 2 :=
  bounded_load _ ht standard_observation

theorem decision (ht : Times n t) (ha : 0 ≤ a) : a ≤ A ht ↔ Load (grid ht) t Z a :=
  capacity_iff _ ht signed ha

theorem attained_grid (ht : Times n t) : Load (grid ht) t Z (A ht) :=
  (exists_load _ ht signed).2

theorem grid_dual (ht : Times n t) :
    √(A ht) = sInf ((fun ξ => support t ((grid ht).sizes ξ)) '' Tests Z) :=
  dual_formula _ ht signed

theorem grid_primal (ht : Times n t) (hb : 0 ≤ b) :
    b^2 ≤ A ht ↔ theta (grid ht) t Z b ≤ 0 :=
  primal_formula _ ht signed hb

theorem grid_upper (ht : Times n t) : Canonical.value ≤ A ht := by
  obtain ⟨P,hP,hh⟩ := (Canonical.natural_iff observations Canonical.maximum.1.1).2 le_rfl
  obtain ⟨D,hD,h⟩ := Remaining.accept_iff.mp hh
  apply (decision ht Canonical.maximum.1.1.le).mpr
  refine (on_path _ ht).mpr ⟨D,?_,P,hP,fun i hi => ?_⟩
  · filter_upwards [hD,Lp.coeFn_add Z D] with ω hω he
    rw [he];exact hω
  rcases (Nat.zero_le i).eq_or_lt with rfl|hp
  · rw [Ladder.full_risk,ht.start]
    exact h.1
  rcases hi.eq_or_lt with rfl|hi
  · rw [Ladder.no_risk,ht.finish,mul_zero]; simp [capacityAt]
  rw [grid,node_error ht hp hi]
  exact h.2 (t i) (ht.range hi.le)

theorem grid_pos (ht : Times n t) : 0 < A ht :=
  Canonical.maximum.1.1.trans_le (grid_upper ht)

/-- Each old interior time occurs at an interior index of the new grid. -/
def Refines (m : ℕ) (s : ℕ → ℝ) (n : ℕ) (t : ℕ → ℝ) :=
  ∀ i, 0 < i → i < n → ∃ j, 0 < j ∧ j < m ∧ t i = s j

theorem refinement (ht : Times n t) (hs : Times m s) (h : Refines m s n t) :
    A hs ≤ A ht := by
  refine restrict_capacity _ _ ht hs (fun i hi hin => ?_) signed
  obtain ⟨j,hj,hjm,he⟩ := h i hi hin
  refine ⟨j,hjm.le,he,?_⟩
  rw [grid,grid,at_node ht hi hin,at_node hs hj hjm,he]

end RegularCapacity.GridGame
end
