import RegularCapacity.Register.Membership

/-!
# Choosing the sign of the move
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

def slopeCost (p q t : ℕ) := p*(t+rowCost q t+1+1)+1
def sideCost (p q t : ℕ) := ((3+t+1)+potentialCost p t+1)+vector q t t+1
def orientCost (p q t : ℕ) :=
  slopeCost p q t+1+sideCost p q t+3+t+(t+1)+2

theorem orient_cost (ha : ArrayCost A t U) (hw : Batch A t W)
    (he : Expr A t η) (hb : Expr A t β) (hm : Expr A t M)
    (hy : Batch A t Y) (hv : Batch A t V) :
    Batch A (orientCost p q t) (fun ω =>
      orient (U ω) (W ω) (η ω) (β ω) (M ω) (Y ω) (V ω)) := by
  have h := (ha.mv hv).scale he
  have hs : Expr A (slopeCost p q t) (fun ω => slope (U ω) (W ω) (η ω) (V ω)) :=
    Batch.sum_vec (X := fun ω i => W ω i * (η ω*(U ω i ⬝ᵥ V ω))) fun i => (hw i).mul (h i)
  have hp := (((Expr.literal (A := A) two).mul hb).mul (potential_cost hm hw)).mul (hy.dot hv)
  refine ((hs.neg.le hp).branch hv hv.neg).congr fun ω i => ?_
  unfold orient
  split <;> simp

def directionCost (p q t : ℕ) := orientCost p q (t + pickCost p q t)

theorem direction_cost (ha : ArrayCost A t U) (hw : Batch A t W) (hs : Flags A t S)
    (he : Expr A t η) (hb : Expr A t β) (hm : Expr A t M)
    (hp : ArrayCost A t (proj U X S R)) (hy : Batch A t Y) :
    Batch A (directionCost p q t) (fun ω =>
      Color.direction (U ω) (X ω) (S ω) (R ω) (W ω) (η ω) (β ω) (M ω) (Y ω)) :=
  let h := Nat.le_add_right t (pickCost p q t)
  orient_cost (ha.mono h) (hw.mono h) (he.mono h) (hb.mono h) (hm.mono h)
    (hy.mono h) ((pick_cost ha hw hs he hb hm hp).mono (Nat.le_add_left _ _))

end RegularCapacity.Register
end

/-!
# Polynomial cost of the deterministic choice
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

variable {g : ℕ → ℕ → ℕ}

theorem poly_vector {f : ℕ → ℕ → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun p q => vector q (f p q) (g p q)) :=
  .add (.mul .cols (.add (.add (.add hf hg) (.const _)) (.const _))) (.const _)

theorem poly_potential (hg : Poly g) :
    Poly (fun p q => potentialCost p (g p q)) :=
  .add (.add hg (.add (.mul .rows (.add hg (.const _))) (.const _))) (.const _)

theorem poly_row (hg : Poly g) :
    Poly (fun p q => rowCost q (g p q)) := .add (.add hg (poly_vector hg hg)) (.const _)

theorem poly_candidate (hg : Poly g) :
    Poly (fun p q => candidateCost p q (g p q)) := by
  have hr := poly_row hg
  have hc : Poly (fun p q => curveCost p q (g p q)) :=
    .add (.mul .rows (.add (.add (.add hg (.add (.add hr hr) (.const _)))
      (.const _)) (.const _))) (.const _)
  have hd : Poly (fun p q => criterionCost p q (g p q)) :=
    .add (.add (.add (.add hg (poly_potential hg)) (.const _))
      (.add (.add (poly_vector hg hg) (.const _)) (.const _))) (.const _)
  exact .add (.add hg (.add (.add hc hd) (.const _))) (.const _)

theorem poly_pick (hg : Poly g) : Poly (fun p q => pickCost p q (g p q)) := by
  have hh := poly_candidate hg
  have hf : Poly (fun p q => firstCost q (candidateCost p q (g p q))) :=
    .add (.add hh (.add (.add (.add (.mul .cols (.add hh (.const _))) (.const _))
      (.const _)) (.const _))) (.const _)
  exact .add (.mul .cols (.add (.add (.add (.add hf hg) (.const _)) (.const _))
    (.const _))) (.const _)

theorem poly_orient (hg : Poly g) :
    Poly (fun p q => orientCost p q (g p q)) := by
  have hs : Poly (fun p q => slopeCost p q (g p q)) :=
    .add (.mul .rows (.add (.add (.add hg (poly_row hg)) (.const _)) (.const _))) (.const _)
  have hh : Poly (fun p q => sideCost p q (g p q)) :=
    .add (.add (.add (.add (.add (.add (.const _) hg) (.const _))
      (poly_potential hg)) (.const _)) (poly_vector hg hg)) (.const _)
  exact .add (.add (.add (.add (.add (.add hs (.const _)) hh) (.const _)) hg)
    (.add hg (.const _))) (.const _)

theorem poly_direction (hg : Poly g) :
    Poly (fun p q => directionCost p q (g p q)) := poly_orient (hg.add (poly_pick hg))

end RegularCapacity.Register
end
