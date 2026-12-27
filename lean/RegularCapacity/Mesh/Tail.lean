import RegularCapacity.Mesh.Optimal

/-!
# Equivalence of suffix constraints and a sampled continuous variance budget
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Mesh

open MeasureTheory Filter Topology Set
open Columns Projection Retiming Flow
open Smoothing (normal)
open scoped Real
variable {n i j : ℕ} {a b c s x y : ℝ} {M N : Law} {t g : ℕ → ℝ} {L : ℕ → Law}
  {P Q R : Columns.Path} {v : ℝ → ℝ}
open Initialization
variable {B u τ : ℕ → ℝ}

def savings (n : ℕ) (g : ℕ → ℝ) (i : ℕ) :=
  total (fun j => g j ^ 2) n - total (fun j => g j ^ 2) i

theorem savings_sum (g : ℕ → ℝ) (hi : i ≤ n) :
    savings n g i = ∑ j ∈ Finset.Ico i n, g j ^ 2 :=
  (Finset.sum_Ico_eq_sub _ hi).symm

theorem savings_step (n : ℕ) (g : ℕ → ℝ) (i : ℕ) :
    savings n g i = g i ^ 2 + savings n g (i+1) := by
  rw [savings,savings,total_succ]
  ring

theorem savings_end (n : ℕ) (g : ℕ → ℝ) : savings n g n = 0 := sub_self _

theorem savings_le (ht : Times n t)
    (hg : ∀ i < n, g i ^ 2 ≤ spent P (t i) (t (i+1))) (hi : i ≤ n) :
    savings n g i ≤ capacityAt P.h (t i) := by
  induction hi using Nat.decreasingInduction with
  | self => rw [savings_end,ht.finish,(clock_of P).terminal]
  | of_succ i hi ih =>
    rw [savings_step,split_at P (ht.ordered _ _ (Nat.le_succ _) hi) (ht.range hi).2]
    exact add_le_add (hg i hi) ih

theorem exact_savings (ht : Times n t) (P : Columns.Path) (hi : i ≤ n) :
    savings n (weights P t) i = capacityAt P.h (t i) := by
  induction hi using Nat.decreasingInduction with
  | self => rw [savings_end,ht.finish,(clock_of P).terminal]
  | of_succ i hi ih =>
    rw [savings_step,ih,split_at P (ht.ordered _ _ (Nat.le_succ _) hi) (ht.range hi).2]
    exact congrArg (· + capacityAt P.h (t (i+1))) (mass_sq _ _ _)

def Tail (n : ℕ) (t B : ℕ → ℝ) :=
  ∃ g L, Chain n t g L ∧ ∀ i ≤ n, B i ≤ savings n g i

def Budget (n : ℕ) (t B : ℕ → ℝ) :=
  ∃ P : Columns.Path, Full P ∧ ∀ i ≤ n, B i ≤ capacityAt P.h (t i)

theorem budget_iff (ht : Times n t) : Tail n t B ↔ Budget n t B := by
  constructor
  · rintro ⟨g,L,hc,hb⟩
    obtain ⟨P,hP,hg⟩ := hc.interpolate
    exact ⟨P,hP.1,fun i hi => (hb i hi).trans (savings_le ht hg hi)⟩
  rintro ⟨P,hP,hb⟩
  exact ⟨_,_,realize ht hP,fun i hi => (hb i hi).trans_eq (exact_savings ht P hi).symm⟩

theorem Tail.bound (h : Tail n t B) (hi : i ≤ n) : B i ≤ 1 - t i := by
  obtain ⟨g,L,hc,hb⟩ := h
  obtain ⟨P,_,hg⟩ := hc.interpolate
  exact (hb i hi).trans ((savings_le hc.toTimes hg hi).trans
    (Remaining.capacity_bound _ (hc.range hi)))

end RegularCapacity.Mesh
end

/-!
# Early column times give the same feasibility problem for each row
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Mesh

open MeasureTheory Filter Topology Set
open Columns Projection Retiming Flow
open Smoothing (normal)
open scoped Real
variable {n i j : ℕ} {a b c s x y : ℝ} {M N : Law} {t g : ℕ → ℝ} {L : ℕ → Law}
  {P Q R : Columns.Path} {v : ℝ → ℝ}
open Retiming (Grid)
variable {B u τ : ℕ → ℝ}

def Early (n : ℕ) (t g : ℕ → ℝ) :=
  ∃ τ L, Chain n τ g L ∧ ∀ i ≤ n, t i ≤ τ i

def Cells (n : ℕ) (t B : ℕ → ℝ) :=
  ∃ g, Early n t g ∧ ∀ i < n, B i - B (i+1) ≤ g i ^ 2

theorem early_times (h : Grid B t n) (hs : Schedule (capacityAt P.h) B t τ n) :
    Times n τ := ⟨h.positive,hs.start,hs.finish,hs.ordered⟩

theorem early_iff (h : Grid B t n) : Tail n t B ↔ Cells n t B := by
  rw [budget_iff (show Times n t from ⟨h.positive,h.start,h.finish,h.ordered⟩)]
  constructor
  · rintro ⟨P,hp,hb⟩
    obtain ⟨τ,hs,_⟩ := (clock_of P).retime h hb
    have ht := early_times h hs
    refine ⟨_,⟨τ,_,realize ht hp,hs.early⟩,fun i hi => (hs.drops _ hi).trans_eq ?_⟩
    rw [split_at P (ht.ordered _ _ (Nat.le_succ _) hi) (ht.range hi).2,add_sub_cancel_right]
    exact (mass_sq _ _ _).symm
  rintro ⟨g,⟨τ,L,hc,he⟩,hg⟩
  obtain ⟨P,hp,hs⟩ := hc.interpolate
  have hx : Schedule (capacityAt P.h) B t τ n := by
    refine ⟨hc.start,hc.finish,hc.ordered,he,fun i hi => ?_⟩
    rw [split_at P (hc.ordered _ _ (Nat.le_succ _) hi) (hc.range hi).2,add_sub_cancel_right]
    exact (hg _ hi).trans (hs _ hi)
  exact ⟨P,hp.1,hx.feasible (clock_of _) h⟩

theorem norm_iff (h : Grid B t n) (ha : 0 ≤ a) (hu : ∀ i < n, 0 ≤ u i)
    (hb : ∀ i < n, B i - B (i+1) = a*u i ^ 2) :
    Tail n t B ↔ ∃ g, Early n t g ∧ ∀ i < n, √a * u i ≤ g i := by
  rw [early_iff h]
  constructor
  · rintro ⟨g,he,hg⟩
    refine ⟨g,he,fun i hi => ?_⟩
    obtain ⟨τ,L,hc,_⟩ := he
    have hn := (hc.edge _ hi).1
    exact (le_abs_self _).trans ((sq_le_sq.mp (by
      rw [mul_pow,Real.sq_sqrt ha,← hb i hi];exact hg i hi)).trans_eq (abs_of_nonneg hn))
  rintro ⟨g,he,hg⟩
  refine ⟨g,he,fun i hi => ?_⟩
  rw [hb i hi,← Real.sq_sqrt ha,← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (hu i hi)) (hg i hi) 2

end RegularCapacity.Mesh
end
