import RegularCapacity.Register.Syntax

/-!
# Scalar comparisons and finite sums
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

theorem zero (A : Bank Ω) : Expr A 1 (fun _ => 0) := .literal (zeros _ 0)
theorem one (A : Bank Ω) : Expr A 1 (fun _ => 1) := .literal Width.one
theorem nat (A : Bank Ω) (n : ℕ) : Expr A (n+1) (fun _ => n) := .literal (Width.nat n)

theorem Expr.div (hx : Expr A t x) (hy : Expr A u y) :
    Expr A (t+u+2) (fun ω => x ω/y ω) := by
  simp only [div_eq_mul_inv]
  exact (hx.mul hy.inv).mono (by omega)

theorem Expr.sq (hx : Expr A t x) : Expr A (t+t+1) (fun ω => (x ω)^2) := by
  simp only [_root_.sq];exact hx.mul hx

theorem Expr.relu (hx : Expr A t x) : Expr A (2*t+3) (fun ω => max (x ω) 0) := by
  refine ((hx.choose (zero _) (zero _) hx).mono (by omega)).congr fun ω => ?_
  split
  · exact (max_eq_right (by assumption)).symm
  exact (max_eq_left (not_le.mp (by assumption)).le).symm

theorem Expr.abs (hx : Expr A t x) : Expr A (3*t+3) (fun ω => |x ω|) := by
  refine (((zero _).choose hx hx hx.neg).mono (by omega)).congr fun ω => ?_
  split
  · exact (abs_of_nonneg (by assumption)).symm
  exact (abs_of_neg (not_le.mp (by assumption))).symm

theorem Expr.sign (hx : Expr A t x) :
    Expr A (t+5) (fun ω => if 0 ≤ x ω then 1 else -1) :=
  ((zero _).choose hx (one _) (one _).neg).mono (by omega)

theorem Batch.sum (h : Batch A t f) (I : Finset ι) :
    Expr A (I.card*(t+1)+1) (fun ω => ∑ i ∈ I, f ω i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using zero A
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,Nat.succ_mul]
    exact ((h i).add ih).mono (by omega)

theorem Batch.total [Fintype ι] (h : Batch A t f) :
    Expr A (Fintype.card ι*(t+1)+1) (fun ω => ∑ i, f ω i) := h.sum Finset.univ

theorem Batch.sum_vec (h : Batch A t X) :
    Expr A (q*(t+1)+1) (fun ω => ∑ i, X ω i) := by
  simpa only [Fintype.card_fin] using h.total

end RegularCapacity.Register
end

/-!
# Indicators, strict tests and conditional evaluation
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

def flag (F : Ω → Prop) : Wire Ω := fun ω => if F ω then 1 else 0
def Test (A : Bank Ω) (t : ℕ) (F : Ω → Prop) := Expr A t (flag F)

theorem Test.mono (hf : Test A t F) (h : t ≤ u) : Test A u F := Expr.mono hf h
theorem Test.extend (hf : Test A t F) (h : A ⊆ B) : Test B t F := Expr.extend hf h

theorem Test.congr (hf : Test A t F) (h : ∀ ω, F ω ↔ G ω) : Test A t G := by
  rwa [← funext fun ω => propext (h ω)]

theorem flag_fits (F : Ω → Prop) (ω : Ω) : Fits 0 (flag F ω) := by
  unfold flag;split
  · exact Width.one
  exact zeros _ _

theorem Expr.le (hx : Expr A t x) (hy : Expr A u y) :
    Test A (t+u+3) (fun ω => x ω ≤ y ω) := by
  exact (hx.choose hy (one _) (zero _)).mono (by omega)

theorem Expr.lt (hx : Expr A t x) (hy : Expr A u y) :
    Test A (t+u+3) (fun ω => x ω < y ω) := by
  apply Expr.congr ((hy.choose hx (zero _) (one _)).mono (by omega))
  intro ω
  simp only [flag,← not_le (a := y ω) (b := x ω),ite_not]

theorem Test.and (hf : Test A t F) (hg : Test A u G) :
    Test A (t+u+1) (fun ω => F ω ∧ G ω) := by
  apply Expr.congr (Expr.mul hf hg)
  intro ω
  by_cases h : F ω <;> simp [flag,h]

theorem Test.neg (hf : Test A t F) : Test A (t+2) (fun ω => ¬ F ω) := by
  apply Expr.congr (((one _).sub hf).mono (by omega))
  intro ω
  by_cases h : F ω <;> simp [flag,h]

theorem Test.ite (hf : Test A t F) (hx : Expr A u x) (hy : Expr A n y) :
    Expr A (t+u+n+2) (fun ω => if F ω then x ω else y ω) := by
  apply Expr.congr (((one _).choose hf hx hy).mono (by omega))
  intro ω
  by_cases h : F ω <;> simp [flag,h]

theorem Test.branch (hf : Test A t F) (hx : Batch A u f) (hy : Batch A n g) :
    Batch A (t+u+n+2) (fun ω => if F ω then f ω else g ω) := by
  intro i
  exact (hf.ite (hx i) (hy i)).congr fun ω => by dsimp only; split <;> rfl

end RegularCapacity.Register
end

/-!
# Vector operations with explicit scalar expression costs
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

theorem Batch.add (hf : Batch A t f) (hg : Batch A u g) :
    Batch A (t+u+1) (fun ω => f ω + g ω) := fun i => (hf i).add (hg i)

theorem Batch.sub (hf : Batch A t f) (hg : Batch A u g) :
    Batch A (t+u+1) (fun ω => f ω - g ω) := fun i => (hf i).sub (hg i)

theorem Batch.neg (hf : Batch A t f) :
    Batch A (t+1) (fun ω => -f ω) := fun i => (hf i).neg

theorem Batch.scale (hf : Batch A t f) (hx : Expr A u x) :
    Batch A (u+t+1) (fun ω => x ω • f ω) := fun i => hx.mul (hf i)

theorem Batch.dot (hx : Batch A t X) (hy : Batch A u Y) :
    Expr A (q*(t+u+1+1)+1) (fun ω => X ω ⬝ᵥ Y ω) :=
  Batch.sum_vec (X := fun ω i => X ω i * Y ω i) fun i => (hx i).mul (hy i)

theorem Batch.energy (hx : Batch A t X) :
    Expr A (q*(t+t+1+1)+1) (fun ω => Spectral.energy (X ω)) :=
  (hx.dot hx).congr fun _ => (energy_dot _).symm

theorem Batch.sign (hx : Batch A t X) :
    Batch A (t+5) (fun ω => Readout.sign (X ω)) := fun i => (hx i).sign

theorem Batch.relu (hx : Batch A t X) :
    Batch A (2*t+3) (fun ω => Readout.relu (X ω)) := fun i => (hx i).relu

theorem ArrayCost.row (h : ArrayCost A t U) (i : Fin p) :
    Batch A t (fun ω => U ω i) := h i

theorem ArrayCost.trans (h : ArrayCost A t U) :
    ArrayCost A t (fun ω => (U ω)ᵀ) := fun i j => h j i

theorem ArrayCost.mv (h : ArrayCost A t U) (hx : Batch A u X) :
    Batch A (q*(t+u+1+1)+1) (fun ω => U ω *ᵥ X ω) := fun i => (h.row i).dot hx

theorem Batch.mix (hx : Batch A t X) (hy : Batch A u Y) (ha : Expr A m x) :
    Batch A ((1+m+1+t+1)+(m+u+1)+1) (fun ω => Repair.mix (x ω) (X ω) (Y ω)) :=
  (hx.scale ((one _).sub ha)).add (hy.scale ha)

theorem Batch.short (hx : Batch A t X) (ha : ArrayCost A u U) (hb : Expr A m x) :
    Batch A (2*(m+(q*(u+t+1+1)+1)+1)+3) (fun ω => Repair.short (U ω) (x ω) (X ω)) :=
  fun i => (hb.sub (ha.mv hx i)).relu

end RegularCapacity.Register
end
