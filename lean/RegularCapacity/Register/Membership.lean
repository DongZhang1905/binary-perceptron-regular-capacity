import RegularCapacity.Register.Mask

/-!
# Computing active sets, protected rows and finite cardinalities
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Register

open MeasureTheory Filter Topology Set
open Width Matrix Spectral Sampling Replacement Obstruction Repair Color Minor
open scoped Real
variable {Ω ι κ : Type} {p q t u n m k d j i r : ℕ} {a b : ℝ}
variable {A B C : Bank Ω} {x y z v : Wire Ω}
variable {f g : Ω → ι → ℝ} {U : Ω → Extension.Mat p q}
  {X Y Z V : Ω → Vec q} {W : Ω → Vec p} {P : Ω → Square q}
open scoped Classical
variable {F G : Ω → Prop}
variable {S : Ω → Finset (Fin q)} {R : Ω → Finset (Fin p)}
  {b η β M h D : Wire Ω}

def Flags (A : Bank Ω) (t : ℕ) (S : Ω → Finset (Fin q)) :=
  ∀ i, Test A t (fun ω => i ∈ S ω)

theorem Flags.mono (hs : Flags A t S) (h : t ≤ u) : Flags A u S :=
  fun i => (hs i).mono h

theorem Flags.extend (hs : Flags A t S) (h : A ⊆ B) : Flags B t S :=
  fun i => (hs i).extend h

theorem Flags.card (hs : Flags A t S) :
    Expr A (q*(t+1)+1) (fun ω => ((S ω).card:ℝ)) := by
  have hb : Batch A t (fun ω i => flag (fun γ => i ∈ S γ) ω) := hs
  refine hb.sum_vec.congr fun ω => ?_
  have he (i : Fin q) : flag (fun γ => i ∈ S γ) ω =
      if i ∈ S ω then (1:ℝ) else 0 := by
    by_cases hi : i ∈ S ω <;> simp [flag,hi]
  simp only [he,← Finset.sum_filter]
  simp

theorem active_cost (hx : Batch A t X) (hh : Expr A t h) :
    Flags A (4*t+8) (fun ω => active (h ω) (X ω)) := by
  intro i
  refine (((hx i).abs.lt ((one _).sub hh)).mono (by omega)).congr fun ω => ?_
  simp [active]

theorem guard_cost (ha : ArrayCost A t U) (hy : Batch A t Y)
    (hz : Batch A t Z) (hd : Expr A t D) :
    Flags A (vector q t (t+t+1)+(t+1)+3)
      (fun ω => Color.guard (U ω) (Z ω) (Y ω) (D ω)) := by
  intro i
  refine (((ha.mv (hy.sub hz)) i).le hd.neg).congr fun ω => ?_
  simp [Color.guard,mulVec]

theorem Flags.below (hs : Flags A t S) (ht : 1 ≤ t) (i : Fin q) :
    Flags A t (fun ω => (S ω).filter fun j => j < i) := by
  intro j
  by_cases hj : j < i
  · exact (hs j).congr fun ω => by simp [hj]
  exact ((zero A).mono ht).congr fun ω => by simp [flag,hj]

end RegularCapacity.Register
end

/-!
# A deterministic comparison circuit for the least admissible coordinate
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Register

open MeasureTheory Filter Topology Set
open Width Matrix Spectral Sampling Replacement Obstruction Repair Color Minor
open scoped Real
variable {Ω ι κ : Type} {p q t u n m k d j i r : ℕ} {a b : ℝ}
variable {A B C : Bank Ω} {x y z v : Wire Ω}
variable {f g : Ω → ι → ℝ} {U : Ω → Extension.Mat p q}
  {X Y Z V : Ω → Vec q} {W : Ω → Vec p} {P : Ω → Square q}
open scoped Classical
variable {F G : Ω → Prop}
variable {S : Ω → Finset (Fin q)} {R : Ω → Finset (Fin p)}
  {b η β M h D : Wire Ω}

def First (S : Finset (Fin q)) (i : Fin q) :=
  i ∈ S ∧ ∀ j ∈ S, i ≤ j

theorem first_empty (S : Finset (Fin q)) (i : Fin q) :
    First S i ↔ i ∈ S ∧ (((S.filter (· < i)).card:ℝ) ≤ 0) := by
  have hh (n : ℕ) : (n:ℝ) ≤ 0 ↔ n = 0 := by norm_cast;omega
  simp only [First,hh,Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem,Finset.mem_filter]
  simp only [not_and,not_lt]

def select (S : Finset (Fin q)) (P : Square q) : Vec q :=
  fun j => ∑ i, if First S i then P j i else 0

theorem select_eq (S : Finset (Fin q)) (P : Square q) :
    select S P = if h : S.Nonempty then fun j => P j (S.min' h) else 0 := by
  split
  next h =>
    have he (i : Fin q) : First S i ↔ i = S.min' h := by
      constructor
      · intro hi
        exact le_antisymm (hi.2 _ (S.min'_mem h)) (S.min'_le _ hi.1)
      rintro rfl
      exact ⟨S.min'_mem h,fun j hj => S.min'_le j hj⟩
    funext j
    simp [select,he]
  next h =>
    rw [Finset.not_nonempty_iff_eq_empty.mp h]
    funext j
    simp [select,First]

def firstCost (q t : ℕ) := t+(q*(t+1)+1+1+3)+1

theorem Flags.first (hs : Flags A t S) (ht : 1 ≤ t) (i : Fin q) :
    Test A (firstCost q t) (fun ω => First (S ω) i) :=
  ((hs i).and ((hs.below ht i).card.le (zero _))).congr fun _ => (first_empty _ _).symm

def selectCost (q t u : ℕ) := q*(firstCost q t+u+1+2+1)+1

theorem selection (hs : Flags A t S) (ht : 1 ≤ t) (hp : ArrayCost A u P) :
    Batch A (selectCost q t u) (fun ω => select (S ω) (P ω)) := by
  intro j
  exact Batch.sum_vec (X := fun ω i => if First (S ω) i then P ω j i else 0)
    fun i => (hs.first ht i).ite (hp j i) (zero _)

end RegularCapacity.Register
end

/-!
# Quadratic criteria evaluated for every projected column
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Register

open MeasureTheory Filter Topology Set
open Width Matrix Spectral Sampling Replacement Obstruction Repair Color Minor
open scoped Real
variable {Ω ι κ : Type} {p q t u n m k d j i r : ℕ} {a b : ℝ}
variable {A B C : Bank Ω} {x y z v : Wire Ω}
variable {f g : Ω → ι → ℝ} {U : Ω → Extension.Mat p q}
  {X Y Z V : Ω → Vec q} {W : Ω → Vec p} {P : Ω → Square q}
open scoped Classical
variable {F G : Ω → Prop}
variable {S : Ω → Finset (Fin q)} {R : Ω → Finset (Fin p)}
  {b η β M h D : Wire Ω}

def potentialCost (p t : ℕ) := t + (p*(t+1)+1) + 1

theorem potential_cost (hm : Expr A t M) (hw : Batch A t W) :
    Expr A (potentialCost p t) (fun ω => potential (M ω) (W ω)) :=
  hm.add hw.sum_vec

def rowCost (q t : ℕ) := t + vector q t t + 1
def curveCost (p q t : ℕ) := p*(t+(rowCost q t+rowCost q t+1)+1+1)+1

theorem curve_cost (ha : ArrayCost A t U) (hw : Batch A t W) (he : Expr A t η)
    (hv : Batch A t V) :
    Expr A (curveCost p q t) (fun ω => curve (U ω) (W ω) (η ω) (V ω)) := by
  have h := (ha.mv hv).scale he
  exact Batch.sum_vec (X := fun ω i => W ω i * (η ω*(U ω i ⬝ᵥ V ω))^2)
    fun i => (hw i).mul (h i).sq

def criterionCost (p q t : ℕ) :=
  (t+potentialCost p t+1)+(vector q t t+9+1)+1

theorem criterion_cost (hw : Batch A t W) (hb : Expr A t β) (hm : Expr A t M)
    (hv : Batch A t V) :
    Expr A (criterionCost p q t)
      (fun ω => β ω*potential (M ω) (W ω)*(energy (V ω)-1/16)) := by
  have h : Fits 8 (1/16) := by convert Width.one.div (two.pow 4) using 1;norm_num
  exact (hb.mul (potential_cost hm hw)).mul (hv.energy.sub (.literal h))

def candidateCost (p q t : ℕ) := t+(curveCost p q t + criterionCost p q t + 3)+1

def options (U : Ω → Extension.Mat p q) (X : Ω → Vec q) (S : Ω → Finset (Fin q))
    (R : Ω → Finset (Fin p)) (W : Ω → Vec p) (η β M : Wire Ω) (ω : Ω) :=
  candidates (project (U ω) (X ω) (S ω) (R ω)) (U ω) (S ω) (W ω) (η ω) (β ω) (M ω)

theorem candidates_cost (ha : ArrayCost A t U) (hw : Batch A t W) (hs : Flags A t S)
    (he : Expr A t η) (hb : Expr A t β) (hm : Expr A t M)
    (hp : ArrayCost A t (proj U X S R)) :
    Flags A (candidateCost p q t) (options U X S R W η β M) := by
  intro i
  have hv : Batch A t (fun ω => project (U ω) (X ω) (S ω) (R ω) (Color.unit i)) :=
    fun j => hp j i
  exact ((hs i).and ((curve_cost ha hw he hv).le (criterion_cost hw hb hm hv))).congr
    fun ω => by simp only [options,candidates,Finset.mem_filter]

def pickCost (p q t : ℕ) := selectCost q (candidateCost p q t) t

theorem pick_cost (ha : ArrayCost A t U) (hw : Batch A t W) (hs : Flags A t S)
    (he : Expr A t η) (hb : Expr A t β) (hm : Expr A t M)
    (hp : ArrayCost A t (proj U X S R)) :
    Batch A (pickCost p q t) (fun ω =>
      pick (project (U ω) (X ω) (S ω) (R ω)) (U ω) (S ω) (W ω) (η ω) (β ω) (M ω)) := by
  refine (selection (candidates_cost ha hw hs he hb hm hp)
    (by unfold candidateCost;omega) hp).congr fun ω j => ?_
  rw [select_eq]
  simp only [pick,options,proj]
  split <;> rename_i h <;> simp [h,Minor.columns]

end RegularCapacity.Register
end
