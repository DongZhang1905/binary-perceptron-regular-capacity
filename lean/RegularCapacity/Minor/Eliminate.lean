import RegularCapacity.Minor.Cramer

/-!
# A shared matrix update for rank-one elimination
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Minor

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Obstruction Repair Color
open scoped Real
variable {ι : Type} [Fintype ι] {p q D H : ℕ} {A : Extension.Mat p q} {x y v : Vec q}
  {S : Finset (Fin q)} {R : Finset (Fin p)} {l : List (Vec q)} {a b : ℝ}

abbrev Square (q : ℕ) := Matrix (Fin q) (Fin q) ℝ

def columns (P : Vec q → Vec q) : Square q := of fun i j => P (Color.unit j) i

def pivot (a : Vec q) (B : Square q) : Square q :=
  let u := B *ᵥ a
  let d := energy u
  of fun i j => B i j - u j/d*u i

def eliminate (S : Finset (Fin q)) (l : List (Vec q)) :=
  l.foldr pivot (columns (mask S))

theorem applied {P : Vec q → Vec q} (h : Frame P) (x : Vec q) :
    columns P *ᵥ x = P x := by
  funext i
  have he : columns P i = P (Color.unit i) := by
    funext j
    rw [columns,of_apply,← dot_unit i (P (Color.unit j)),h.symm,unit_dot]
  rw [mulVec,he,h.symm,unit_dot]

theorem eliminate_eq (S : Finset (Fin q)) (l : List (Vec q)) :
    eliminate S l = columns (reduce S l) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change pivot a (eliminate S l) = _
    rw [ih]
    simp only [pivot,applied (reduced S l)]
    ext i j
    simp only [columns,of_apply,reduce,kill,Pi.sub_apply,
      Pi.smul_apply,smul_eq_mul,unit_dot]

theorem bounded_column {P : Vec q → Vec q} (h : Frame P) (i : Fin q) :
    InBox (P (Color.unit i)) := by
  intro j
  have he : (P (Color.unit i) j)^2 ≤ energy (P (Color.unit i)) :=
    Finset.single_le_sum (f := fun j => (P (Color.unit i) j)^2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ _)
  have hh := he.trans (h.column _)
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

def Stored (H : ℕ) (B : Square q) : Prop :=
  ∃ e : ℕ, 0 < e ∧ e ≤ H ∧ ∀ i j, ∃ z : ℤ, |z| ≤ e ∧ B i j * e = z

theorem elimination (S : Finset (Fin q)) (hD : 0 < D) (hh : ∀ u ∈ l, OnGrid D H u) :
    Stored (bound q H) (eliminate S l) := by
  obtain ⟨e,he,hb,hg⟩ := reduced_grid S hD hh
  rw [eliminate_eq]
  exact ⟨e,he,hb,fun i j => (hg j).bounded (bounded_column (reduced S l) j) i⟩

theorem every_step (S : Finset (Fin q)) (hD : 0 < D) (hh : ∀ u ∈ l, OnGrid D H u)
    (n : ℕ) : Stored (bound q H) (eliminate S (l.drop n)) :=
  elimination S hD fun u hu => hh u (List.mem_of_mem_drop hu)

end RegularCapacity.Minor
end

/-!
# Uniform bounds over all possible choices of face and protected rows
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Minor

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Obstruction Repair Color
open scoped Real
variable {ι : Type} [Fintype ι] {p q D H : ℕ} {A : Extension.Mat p q} {x y v : Vec q}
  {S : Finset (Fin q)} {R : Finset (Fin p)} {l : List (Vec q)} {a b : ℝ}

theorem test_grid (hx : OnGrid D H x) (ha : ∀ i, OnGrid D H (A i))
    (u : Vec q) (hu : u ∈ tests A x R) : OnGrid D H u := by
  rcases List.mem_cons.mp hu with rfl|hi
  · exact hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hi
  exact ha _

theorem project_grid (hD : 0 < D) (hx : OnGrid D H x) (ha : ∀ i, OnGrid D H (A i))
    (S : Finset (Fin q)) (R : Finset (Fin p)) :
    Projected (bound q H) (project A x S R) := reduced_grid S hD (test_grid hx ha)

theorem project_eval (A : Extension.Mat p q) (x : Vec q) (S : Finset (Fin q))
    (R : Finset (Fin p)) : project A x S R = (eliminate S (tests A x R)).mulVec := by
  rw [eliminate_eq]
  exact funext fun _ => (applied (reduced S _) _).symm

theorem list_size (A : Extension.Mat p q) (x : Vec q) (R : Finset (Fin p)) :
    (tests A x R).length ≤ p+1 := by
  simp only [tests,List.length_cons,List.length_map,Finset.length_sort]
  exact Nat.add_le_add_right (by simpa using Finset.card_le_univ R) _

def Direction (H : ℕ) (v : Vec q) := ∃ e : ℕ, 0 < e ∧ e ≤ H ∧ Grid e v ∧ InBox v

theorem bounded_pick {P : Vec q → Vec q} (h : Frame P) (hP : Projected H P)
    (A : Extension.Mat p q) (S : Finset (Fin q)) (w : Vec p) (η β M : ℝ) :
    Direction H (pick P A S w η β M) := by
  obtain ⟨e,he,hb,hg⟩ := hP
  refine ⟨e,he,hb,?_⟩
  unfold pick
  dsimp only
  split
  · exact ⟨hg _,bounded_column h _⟩
  exact ⟨fun j => ⟨0,by simp⟩,fun j => by simp⟩

theorem Direction.neg (h : Direction H v) : Direction H (-v) := by
  obtain ⟨e,he,hb,hg,hv⟩ := h
  refine ⟨e,he,hb,fun j => ?_,fun j => by simpa using hv j⟩
  obtain ⟨z,hz⟩ := hg j
  exact ⟨-z,by simp [hz]⟩

theorem bounded_direction (hD : 0 < D) (hx : OnGrid D H x) (ha : ∀ i, OnGrid D H (A i))
    (S : Finset (Fin q)) (R : Finset (Fin p)) (w : Vec p) (η β M : ℝ) (y : Vec q) :
    Direction (bound q H) (direction A x S R w η β M y) := by
  have ht := bounded_pick (reduced S (tests A x R)) (project_grid hD hx ha S R) A S w η β M
  unfold Color.direction orient
  split
  · exact ht
  exact ht.neg

end RegularCapacity.Minor
end

/-!
# An explicit polynomial bit bound independent of the elimination depth
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Minor

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Obstruction Repair Color
open scoped Real
variable {ι : Type} [Fintype ι] {p q D H : ℕ} {A : Extension.Mat p q} {x y v : Vec q}
  {S : Finset (Fin q)} {R : Finset (Fin p)} {l : List (Vec q)} {a b : ℝ}

def bits (q t : ℕ) := (q*2+(t+1)*2)*q

theorem bit_bound (q t : ℕ) : bound q (2^t) ≤ 2^bits q t := by
  have hq : q+1 ≤ 2^q := Nat.lt_two_pow_self
  have ht : 2^t + 1 ≤ 2^(t+1) := by
    rw [pow_succ]
    have hp : 0 < (2:ℕ)^t := by positivity
    omega
  rw [bits,pow_mul,pow_add,pow_mul,pow_mul]
  exact Nat.pow_le_pow_left
    (Nat.mul_le_mul (Nat.pow_le_pow_left hq 2) (Nat.pow_le_pow_left ht 2)) _

theorem all_pivots {t : ℕ} (hD : 0 < D) (hx : OnGrid D (2^t) x)
    (ha : ∀ i, OnGrid D (2^t) (A i)) (S : Finset (Fin q)) (R : Finset (Fin p)) (n : ℕ) :
    Stored (2^bits q t) (eliminate S ((tests A x R).drop n)) := by
  obtain ⟨e,he,hb,hh⟩ := every_step S hD (test_grid (R := R) hx ha) n
  exact ⟨e,he,hb.trans (bit_bound _ _),hh⟩

theorem step_bound {t : ℕ} (hD : 0 < D) (hx : OnGrid D (2^t) x)
    (ha : ∀ i, OnGrid D (2^t) (A i)) (S : Finset (Fin q)) (R : Finset (Fin p))
    (w : Vec p) (η β M : ℝ) (y : Vec q) :
    Direction (2^bits q t) (direction A x S R w η β M y) := by
  obtain ⟨e,he,hb,hg,hi⟩ := bounded_direction hD hx ha S R w η β M y
  exact ⟨e,he,hb.trans (bit_bound _ _),hg,hi⟩

end RegularCapacity.Minor
end
