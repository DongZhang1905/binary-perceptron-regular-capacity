import RegularCapacity.BitLP.Row

/-!
# Constraint counts and entry heights for the two finite optimizations
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.BitLP

open MeasureTheory Filter Topology Set
open Polytope Polytope.Form FlowMatrix
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Catalog ι] [Catalog κ] {n r t : ℕ} {v : ι → ℚ} {a p : κ → ℚ}
  {x₀ : ι} {δ : ℚ} {z : ℕ → ℚ} {s w C : Fin n → ℚ}
local notation "I" => Fintype.card ι
local notation "B" => Fintype.card κ

def extra (n i : ℕ) := 2+i+(n+1)*1

def matrixBits (i b t : ℕ) :=
  commonBits i b t + i*(t+1) + i*(2*t+1) + 2*t+10

def vars (n i b : ℕ) := (n+1)*i+n*(i*(b*i))

def inequalities (n i b : ℕ) := commonRows n i b + extra n i + vars n i b *2

omit [Catalog ι] [Catalog κ] [Fintype κ] in
theorem centered (hv : ∀ x, Small t (v x)) :
    ListSize 2 (I*(t+1)+1) (center (κ := κ) (n := n) v) := by
  have h : Line (I*(t+0+1)) (α := Var n ι κ) (total fun x => times (v x) (node n x)) :=
    accumulate (fun x => Line.scale (u := 0) (hv x) (variable_bound _))
  exact equality (t := I*(t+1)) (u := 0) h (literal (zero 0))

omit [Catalog κ] [Fintype κ] in
theorem sign_test (v : ι → ℚ) : ListSize I 1 (signed (κ := κ) (n := n) v) := by
  rw [← Nat.mul_one I]
  apply packed
  intro x
  split
  · exact ⟨Nat.zero_le _,by simp⟩
  exact inequality (variable_bound _) (literal (zero 0))

omit [Catalog ι] [Catalog κ] [Fintype κ] in
theorem variance_test (hv : ∀ x, Small t (v x)) (hd : Small t δ)
    (hz : ∀ i ≤ n, Small t (z i)) :
    ListSize ((n+1)*1) (t+(3+t)+1+I*(2*t+1)+1) (variance (κ := κ) (n := n) v δ z) := by
  rw [← Fintype.card_fin (n+1)]
  exact packed fun i => inequality
    (literal ((hz i.val (Nat.le_of_lt_succ i.isLt)).sub (three.mul hd)))
    (accumulate fun x => Line.scale (u := 0) ((hv x).pow 2) (variable_bound _))

omit [Catalog ι] [Catalog κ] [DecidableEq ι] [DecidableEq κ] in
theorem card_vars (n : ℕ) : Fintype.card (Var n ι κ) = vars n I B :=
  FlowMatrix.size n ι κ

theorem column_matrix (hv : ∀ x, Small t (v x)) (hp : ∀ b, Small t (p b)) (hd : Small t δ)
    (hz : ∀ i ≤ n, Small t (z i)) (x₀ : ι) :
    ListSize (inequalities n I B) (matrixBits I B t) (columns (n := n) v p x₀ δ z) := by
  have h := transition_bound (n := n) hv hp hd x₀ 0
  have hc := centered (n := n) (κ := κ) hv
  have hs := sign_test (n := n) (κ := κ) v
  have he := variance_test (κ := κ) hv hd hz
  have hb := domain (α := Var n ι κ)
  rw [card_vars] at hb
  unfold matrixBits
  refine (((((h.mono (u := commonBits I B t + I*(t+1) + I*(2*t+1) + 2*t+10) le_rfl (by omega)).append (hc.mono le_rfl (by omega))).append
    (hs.mono le_rfl (by omega))).append (he.mono le_rfl (by omega))).append
    (hb.mono le_rfl (by omega))).mono ?_ le_rfl
  unfold inequalities extra
  omega

theorem row_matrix (hv : ∀ x, Small t (v x)) (hp : ∀ b, Small t (p b)) (hd : Small t δ)
    (x₀ : ι) (n : ℕ) :
    ListSize (inequalities n I B) (matrixBits I B t) (rows (n := n) v p x₀ δ) := by
  have h := transition_bound (n := n) hv hp hd x₀ 1
  have hb := domain (α := Var n ι κ)
  rw [card_vars] at hb
  unfold matrixBits
  exact (h.mono (Nat.le_add_right _ (extra n I)) (by omega)).append
    (hb.mono le_rfl (by omega))

end RegularCapacity.BitLP
end

/-!
# Encoding both linear objectives and the complete problems
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.BitLP

open MeasureTheory Filter Topology Set
open Polytope Polytope.Form FlowMatrix
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Catalog ι] [Catalog κ] {n r t : ℕ} {v : ι → ℚ} {a p : κ → ℚ}
  {x₀ : ι} {δ : ℚ} {z : ℕ → ℚ} {s w C : Fin n → ℚ}
local notation "I" => Fintype.card ι
local notation "B" => Fintype.card κ

def cellBits (i b t : ℕ) := i*(b*(i*(t+1)+1)+1)
def objectiveBits (n i b t : ℕ) := n*((t+(2+t))+cellBits i b (2*(t+t+1+(t+t)+1))+1)
def largest (n i b t : ℕ) := matrixBits i b t + objectiveBits n i b t

def encoded (n i b t : ℕ) :=
  (inequalities n i b+1)*((vars n i b+1)*(2*largest n i b t+3))

omit [Catalog ι] [Catalog κ] in
theorem per_cell {F : ι → κ → ι → ℚ} (h : ∀ x b y, Small t (F x b y)) (l : Fin n) :
    Line (cellBits I B t) (FlowMatrix.mean l F) :=
  accumulate fun x => accumulate fun b => accumulate fun y =>
    Line.scale (u := 0) (h x b y) (variable_bound _)

omit [Catalog ι] [Catalog κ] in
theorem objective_row (hv : ∀ x, Small t (v x)) (ha : ∀ b, Small t (a b))
    (hc : ∀ i, Small t (C i)) (hs : ∀ i, Small t (s i)) (hw : ∀ i, Small t (w i)) :
    Line (objectiveBits n I B t) (minimize v a C s w) := by
  have he := accumulate (fun l : Fin n => Line.scale ((hw l).div (two.mul (hs l)))
    (per_cell (fun x b y => (((hv y).sub (hv x)).sub ((hc l).mul (ha b))).pow 2) l))
  rw [Fintype.card_fin] at he
  exact he

omit [Catalog ι] [Catalog κ] in
theorem objective_column (hv : ∀ x, Small t (v x)) (ha : ∀ b, Small t (a b))
    (hw : ∀ i, Small t (w i)) :
    Line (objectiveBits n I B t) (maximize v a w) := by
  have h (i : Fin n) : Line (cellBits I B (2*(t+t+1+(t+t)+1))) (revenue v a i) :=
    per_cell (fun _ b y => ((ha b).mul (hv y)).mono (by omega)) i
  have he := Line.scale (one 0).neg (accumulate
    (fun i => Line.scale ((hw i).mono (Nat.le_add_right _ (2+t))) (h i)))
  rw [zero_add,Fintype.card_fin] at he
  exact he

omit [DecidableEq ι] [DecidableEq κ] [Catalog ι] [Catalog κ] in
theorem fit {H : Rule n ι κ} {f : Entry n ι κ}
    (hh : ListSize (inequalities n I B) (matrixBits I B t) H)
    (hf : Line (objectiveBits n I B t) f) :
    inputLength H f ≤ encoded n I B t := by
  have h := (hh.mono le_rfl (Nat.le_add_right _ (objectiveBits n I B t))).length
    (hf.mono (Nat.le_add_left _ _))
  rw [card_vars] at h
  exact h

theorem rows_bound (hv : ∀ x, Small t (v x)) (ha : ∀ b, Small t (a b))
    (hp : ∀ b, Small t (p b)) (hd : Small t δ) (hc : ∀ i, Small t (C i))
    (hs : ∀ i, Small t (s i)) (hw : ∀ i, Small t (w i)) (x₀ : ι) :
    inputLength (rows v p x₀ δ) (minimize v a C s w) ≤ encoded n I B t :=
  fit (row_matrix hv hp hd x₀ n) (objective_row hv ha hc hs hw)

theorem columns_bound (hv : ∀ x, Small t (v x)) (ha : ∀ b, Small t (a b))
    (hp : ∀ b, Small t (p b)) (hd : Small t δ) (hz : ∀ i ≤ n, Small t (z i))
    (hw : ∀ i, Small t (w i)) (x₀ : ι) :
    inputLength (columns v p x₀ δ z) (maximize v a w) ≤ encoded n I B t :=
  fit (column_matrix hv hp hd hz x₀) (objective_column hv ha hw)

end RegularCapacity.BitLP
end
