import RegularCapacity.Exact.Blocks

/-!
# An executable matrix fold over masked rows
-/
set_option autoImplicit false
section
namespace RegularCapacity.Exact

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Readout Precision
variable {p q k n m t j d : ℕ}
variable {x y v u z : V q} {A : Mat p q} {e : TapeQ k p q}
variable {a b c h δ θ α : ℚ}
variable {B : Mat q q} {S : Finset (Fin q)} {R : Finset (Fin p)} {w : V p}
variable {g η β M b₀ : ℚ}

def pivot (x : V q) (B : Mat q q) : Mat q q :=
  let u := save (B *ᵥ x)
  let h := normSq u
  cache (of fun i j => B i j - u j / h * u i)

def identityOn (S : Finset (Fin q)) : Mat q q :=
  cache (of fun i j => if i ∈ S ∧ i = j then 1 else 0)

def keep (A : Mat p q) (R : Finset (Fin p)) : Mat p q :=
  cache (of fun i j => if i ∈ R then A i j else 0)

def packed (S : Finset (Fin q)) (l : List (V q)) :=
  l.foldr (fun x a => store (pivot x (load a))) (store (identityOn S))

def eliminate (S : Finset (Fin q)) (l : List (V q)) := load (packed S l)

theorem nil_eq (S : Finset (Fin q)) : eliminate S [] = identityOn S :=
  load_store _

theorem cons_eq (S : Finset (Fin q)) (x : V q) (l : List (V q)) :
    eliminate S (x::l) = pivot x (eliminate S l) := load_store _

def projection (A : Mat p q) (x : V q) (S : Finset (Fin q)) (R : Finset (Fin p)) :=
  let Z := keep A R
  eliminate S (x :: (Finset.univ.sort (· ≤ ·)).map (fun i => Z i))

theorem pivot_eq (x : V q) (B : Mat q q) :
    matrix (pivot x B) = Minor.pivot (real x) (matrix B) := by
  ext i j
  simp only [pivot,cache_eq,matrix_apply,of_apply,save_eq,Minor.pivot,Rat.cast_sub,
    Rat.cast_mul,Rat.cast_div,normSq_eq,← real_apply,mv]

theorem identityOn_eq (S : Finset (Fin q)) :
    matrix (identityOn S) = Minor.columns (Color.mask S) := by
  ext i j
  by_cases he : i = j
  · subst j
    by_cases h : i ∈ S <;> simp [identityOn,matrix_apply,cache_eq,Minor.columns,Color.mask,Color.unit,h]
  simp [identityOn,matrix_apply,cache_eq,Minor.columns,Color.mask,Color.unit,Pi.single_apply,he]

theorem keep_eq (A : Mat p q) (R : Finset (Fin p)) :
    matrix (keep A R) = Register.keepRows (matrix A) R := by
  ext i j
  by_cases h : i ∈ R <;> simp [keep,cache_eq,matrix_apply,Register.keepRows,h]

theorem eliminate_eq (S : Finset (Fin q)) (l : List (V q)) :
    matrix (eliminate S l) = Minor.eliminate S (l.map real) := by
  induction l with
  | nil => rw [nil_eq];exact identityOn_eq _
  | cons x l ih =>
    rw [cons_eq]
    rw [pivot_eq,ih];rfl

theorem projection_eq (A : Mat p q) (x : V q) (S : Finset (Fin q)) (R : Finset (Fin p)) :
    matrix (projection A x S R) = Minor.columns (Color.project (matrix A) (real x) S R) := by
  have he : (fun i => real (keep A R i)) = fun i => Register.keepRows (matrix A) R i :=
    funext fun i => by rw [← matrix_row,keep_eq]
  rw [← Register.keep_project (matrix A) R]
  simp only [projection,eliminate_eq,List.map_cons,List.map_map,Function.comp_def,he,
    Minor.eliminate_eq,Color.project,Color.tests]

end RegularCapacity.Exact
end

/-!
# Exact tests for the admissible projected directions
-/
set_option autoImplicit false
section
namespace RegularCapacity.Exact

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Readout Precision
variable {p q k n m t j d : ℕ}
variable {x y v u z : V q} {A : Mat p q} {e : TapeQ k p q}
variable {a b c h δ θ α : ℚ}
variable {B : Mat q q} {S : Finset (Fin q)} {R : Finset (Fin p)} {w : V p}
variable {g η β M b₀ : ℚ}

def potential (M : ℚ) (w : V p) := M+∑ i, w i
def curve (A : Mat p q) (w : V p) (η : ℚ) (v : V q) := ∑ i, w i * (η*(A i ⬝ᵥ v))^2
def slope (A : Mat p q) (w : V p) (η : ℚ) (v : V q) := ∑ i, w i * (η*(A i ⬝ᵥ v))

theorem potential_eq (M : ℚ) (w : V p) :
    (potential M w:ℝ) = Color.potential M (real w) := by
  simp [potential,Color.potential,real]

theorem curve_eq (A : Mat p q) (w : V p) (η : ℚ) (v : V q) :
    (curve A w η v:ℝ) = Color.curve (matrix A) (real w) η (real v) := by
  simp only [curve,Color.curve,Rat.cast_sum,Rat.cast_mul,Rat.cast_pow,dot,matrix_row]
  rfl

theorem slope_eq (A : Mat p q) (w : V p) (η : ℚ) (v : V q) :
    (slope A w η v:ℝ) = Color.slope (matrix A) (real w) η (real v) := by
  simp only [slope,Color.slope,Rat.cast_sum,Rat.cast_mul,dot,matrix_row]
  rfl

def col (B : Mat q q) (j : Fin q) : V q := fun i => B i j

theorem col_eq (A : Mat p q) (u : V q) (S : Finset (Fin q)) (R : Finset (Fin p)) (j : Fin q) :
    real (col (projection A u S R) j) =
      Color.project (matrix A) (real u) S R (Color.unit j) := by
  funext i
  change matrix (projection A u S R) i j = _
  rw [projection_eq];rfl

def choices (A : Mat p q) (B : Mat q q) (S : Finset (Fin q)) (w : V p) (η β M : ℚ) :=
  S.filter fun j => curve A w η (col B j) ≤ β * potential M w * (normSq (col B j)-1/16)

theorem choices_eq (A : Mat p q) (u : V q) (S : Finset (Fin q)) (R : Finset (Fin p))
    (w : V p) (η β M : ℚ) :
    choices A (projection A u S R) S w η β M =
      Color.candidates (Color.project (matrix A) (real u) S R) (matrix A) S (real w) η β M := by
  ext j
  simp only [choices,Color.candidates,Finset.mem_filter]
  rw [← Rat.cast_le (K := ℝ),curve_eq,Rat.cast_mul,Rat.cast_mul,potential_eq,
    Rat.cast_sub,normSq_eq,col_eq]
  norm_num

def pick (A : Mat p q) (B : Mat q q) (S : Finset (Fin q)) (w : V p) (η β M : ℚ) :=
  let I := choices A B S w η β M
  if h : I.Nonempty then col B (I.min' h) else 0

theorem pick_eq (A : Mat p q) (u : V q) (S : Finset (Fin q)) (R : Finset (Fin p))
    (w : V p) (η β M : ℚ) :
    real (pick A (projection A u S R) S w η β M) =
      Color.pick (Color.project (matrix A) (real u) S R) (matrix A) S (real w) η β M := by
  simp only [pick,Color.pick,choices_eq]
  split
  · exact col_eq _ _ _ _ _
  exact real_zero

end RegularCapacity.Exact
end

/-!
# The chosen sign, active set and protected rows
-/
set_option autoImplicit false
section
namespace RegularCapacity.Exact

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Readout Precision
variable {p q k n m t j d : ℕ}
variable {x y v u z : V q} {A : Mat p q} {e : TapeQ k p q}
variable {a b c h δ θ α : ℚ}
variable {B : Mat q q} {S : Finset (Fin q)} {R : Finset (Fin p)} {w : V p}
variable {g η β M b₀ : ℚ}

def orient (A : Mat p q) (w : V p) (η β M : ℚ) (x v : V q) :=
  if -slope A w η v ≤ 2*β*potential M w*(x ⬝ᵥ v) then v else -v

theorem orient_eq (A : Mat p q) (w : V p) (η β M : ℚ) (x v : V q) :
    real (orient A w η β M x v) =
      Color.orient (matrix A) (real w) η β M (real x) (real v) := by
  unfold orient Color.orient
  have hh : -slope A w η v ≤ 2*β*potential M w*(x ⬝ᵥ v) ↔
      -Color.slope (matrix A) (real w) η (real v) ≤
        2*(β:ℝ)*Color.potential M (real w)*(real x ⬝ᵥ real v) := by
    rw [← Rat.cast_le (K := ℝ),Rat.cast_neg,slope_eq,Rat.cast_mul,Rat.cast_mul,
      Rat.cast_mul,potential_eq,dot,Rat.cast_ofNat]
  simp only [hh,apply_ite real,real_neg]

def choose (A : Mat p q) (u : V q) (S : Finset (Fin q)) (R : Finset (Fin p))
    (w : V p) (η β M : ℚ) (x : V q) : V q :=
  let B := store (projection A u S R)
  save (orient A w η β M x (pick A (load B) S w η β M))

theorem choose_eq (A : Mat p q) (u : V q) (S : Finset (Fin q)) (R : Finset (Fin p))
    (w : V p) (η β M : ℚ) (x : V q) :
    real (choose A u S R w η β M x) =
      Color.direction (matrix A) (real u) S R (real w) η β M (real x) := by
  simp only [choose,save_eq,load_store,orient_eq,pick_eq,Color.direction]

def active (h : ℚ) (x : V q) := Finset.univ.filter fun i => |x i| < 1-h
def protect (A : Mat p q) (z x : V q) (D : ℚ) :=
  Finset.univ.filter fun i => A i ⬝ᵥ (x-z) ≤ -D

theorem active_eq (h : ℚ) (x : V q) : active h x = Color.active h (real x) := by
  ext i
  rw [active,Finset.mem_filter,Color.active_iff,real_apply]
  rw [← Rat.cast_lt (K := ℝ),Rat.cast_abs,Rat.cast_sub,Rat.cast_one]
  simp

theorem protect_eq (A : Mat p q) (z x : V q) (D : ℚ) :
    protect A z x D = Color.guard (matrix A) (real z) (real x) D := by
  ext i
  simp only [protect,Color.guard,Finset.mem_filter,matrix_row]
  rw [← Rat.cast_le (K := ℝ),dot,real_sub,Rat.cast_neg]
  simp

def adjust (A : Mat p q) (η h : ℚ) (w : V p) (v : V q) : V p :=
  fun i =>
    let r := h*(η*(A i ⬝ᵥ v))
    w i * (1-r+r^2)

theorem adjust_eq (A : Mat p q) (η h : ℚ) (w : V p) (v : V q) :
    real (adjust A η h w v) = Color.adjust (matrix A) η h (real w) (real v) := by
  funext i
  simp only [real_apply,adjust,Color.adjust,Color.penalty,matrix_row,Rat.cast_mul,
    Rat.cast_add,Rat.cast_sub,Rat.cast_one,Rat.cast_pow,dot]

end RegularCapacity.Exact
end
