import RegularCapacity.Register.Orient

/-!
# Polynomial expressions for a single weight and position update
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
variable {w : Ω → Vec q × Vec p}

def penaltyCost (t : ℕ) := (1+t+1)+(t+t+1)+1

theorem penalty (hx : Expr A t x) :
    Expr A (penaltyCost t) (fun ω => Color.penalty (x ω)) :=
  ((one _).sub hx).add hx.sq

def adjustCost (q t : ℕ) := t+penaltyCost (t+rowCost q t+1)+1

theorem adjust (ha : ArrayCost A t U) (hw : Batch A t W)
    (he : Expr A t η) (hh : Expr A t h) (hv : Batch A t V) :
    Batch A (adjustCost q t) (fun ω => Color.adjust (U ω) (η ω) (h ω) (W ω) (V ω)) :=
  fun i => (hw i).mul (penalty (hh.mul (he.mul ((ha.mv hv) i))))

def stepCond (q t : ℕ) := t+5+2+(q*(t+1)+1)+3

theorem test_active (hs : Flags A t S) (hk : Expr A t b) :
    Test A (stepCond q t) (fun ω => b ω/4 < ((S ω).card:ℝ)) :=
  (hk.div (.literal four)).lt hs.card

def tickCost (t : ℕ) := t+(t+t+1)+1

def updCost (q t : ℕ) := stepCond q t + (tickCost t + adjustCost q t)+t+2

def change (U : Extension.Mat p q) (Y : Vec q) (W : Vec p) (h η b : ℝ) (V : Vec q) :=
  if b/4 < ((active h Y).card:ℝ) then
    (tick h Y V,Color.adjust U η h W V)
  else (Y,W)

theorem updating (ha : ArrayCost A t U) (hy : Batch A t Y) (hw : Batch A t W)
    (he : Expr A t η) (hh : Expr A t h) (hv : Batch A t V) (hk : Expr A t b)
    (hs : Flags A t (fun ω => active (h ω) (Y ω))) :
    let f (ω : Ω) := change (U ω) (Y ω) (W ω) (h ω) (η ω) (b ω) (V ω)
    ∃ B, Run A ((q+p)*updCost q t) B ∧ All B (fun ω => (f ω).1) ∧
      All B (fun ω => (f ω).2) := by
  have hp := test_active hs hk
  have ht := hy.add (hv.scale hh)
  have hu := adjust ha hw he hh hv
  apply save_pair
  · refine ((hp.branch (ht.mono (Nat.le_add_right _ (adjustCost q t))) hy)).congr fun ω i => ?_
    simp only [change,Color.tick];split <;> simp
  refine ((hp.branch (hu.mono (Nat.le_add_left _ (tickCost t))) hw)).congr fun ω i => ?_
  simp only [change];split <;> simp

end RegularCapacity.Register
end

/-!
# Compiling a complete update, including both adaptive sets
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
variable {w : Ω → Vec q × Vec p}

def sets (q t : ℕ) := t+(4*t+8)+(vector q t (t+t+1)+(t+1)+3)
def launch (q t : ℕ) := sets q (t+1) + sets q (t+1) + 3 + (bits q (t+t)+1)
def lead (p q t : ℕ) := launch q t + directionCost p q (launch q t)
def advanceCost (p q t : ℕ) := projCost p q (launch q t) + (q+p)*updCost q (lead p q t)

theorem proj_size (hA : ∀ ω, MatrixSize t (U ω)) (hX : ∀ ω, Sized t (X ω))
    (S : Ω → Finset (Fin q)) (R : Ω → Finset (Fin p)) :
    ∀ ω, MatrixSize (bits q (t+t)) (proj U X S R ω) := by
  intro ω
  have hu := pivot_size (hA ω) (hX ω) (S ω) (R ω) 0
  rw [List.drop_zero,eliminate_eq] at hu
  exact hu

def single (U : Ω → Extension.Mat p q) (X Z Y : Ω → Vec q) (W : Ω → Vec p)
    (h b η β M D : Wire Ω) (ω : Ω) :=
  advance (U ω) (X ω) (Z ω) (h ω) (b ω) (η ω) (β ω) (M ω) (D ω) (Y ω,W ω)

theorem advance_code (ha : ArrayCost A (t+1) U) (hx : Batch A (t+1) X)
    (hz : Batch A (t+1) Z) (hy : Batch A (t+1) Y) (hw : Batch A (t+1) W)
    (hh : Expr A (t+1) h) (hk : Expr A (t+1) b) (he : Expr A (t+1) η)
    (hb : Expr A (t+1) β) (hm : Expr A (t+1) M) (hd : Expr A (t+1) D)
    (hA : ∀ ω, MatrixSize t (U ω)) (hX : ∀ ω, Sized t (X ω)) :
    let f := single U X Z Y W h b η β M D
    ∃ B, Run A (advanceCost p q t) B ∧ All B (fun ω => (f ω).1) ∧
      All B (fun ω => (f ω).2) := by
  have ht : t+1 ≤ sets q (t+1) := by unfold sets;omega
  have hs := (active_cost hy hh).mono (u := sets q (t+1)) (by unfold sets;omega)
  have hr := (guard_cost ha hy hz hd).mono (u := sets q (t+1)) (by unfold sets;omega)
  have hl : sets q (t+1) ≤ launch q t := by unfold launch;omega
  have hu : bits q (t+t)+1 ≤ launch q t := by unfold launch;omega
  obtain ⟨B,hB,hP⟩ := project_cost (ha.mono ht) (hx.mono ht) hr hs hA hX hu
    (by unfold launch;omega)
  have hp := (hP.read (proj_size hA hX _ _)).mono hu
  have hf := ht.trans hl
  have hw' := (hw.mono hf).extend hB.subset
  have hy' := (hy.mono hf).extend hB.subset
  have he' := (he.mono hf).extend hB.subset
  have ha' := (ha.mono hf).extend hB.subset
  have hs' := (hs.mono hl).extend hB.subset
  have hv := direction_cost ha' hw' hs' he' ((hb.mono hf).extend hB.subset)
    ((hm.mono hf).extend hB.subset) hp hy'
  have hj : launch q t ≤ lead p q t := Nat.le_add_right _ _
  obtain ⟨C,hC,hc,hd'⟩ := updating (ha'.mono hj) (hy'.mono hj) (hw'.mono hj) (he'.mono hj)
    ((hh.extend hB.subset).mono (hf.trans hj)) (hv.mono (Nat.le_add_left _ _))
    ((hk.extend hB.subset).mono (hf.trans hj)) (hs'.mono hj)
  exact ⟨C,hB.then_do hC,hc,hd'⟩

end RegularCapacity.Register
end

/-!
# The update bound is polynomial under polynomial input heights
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
variable {w : Ω → Vec q × Vec p}

variable {g : ℕ → ℕ → ℕ}
theorem poly_adjust (hg : Poly g) :
    Poly (fun p q => adjustCost q (g p q)) := by
  have hx := (hg.add (poly_row hg)).add (.const 1)
  have hh := (((Poly.const 1).add hx).add (.const 1)).add ((hx.add hx).add (.const 1))
  exact .add (.add hg (.add hh (.const _))) (.const _)

theorem poly_update (hg : Poly g) :
    Poly (fun p q => updCost q (g p q)) := by
  have ht : Poly (fun p q => tickCost (g p q)) :=
    .add (.add hg (.add (.add hg hg) (.const _))) (.const _)
  have he : Poly (fun p q => stepCond q (g p q)) :=
    .add (.add (.add (.add hg (.const _)) (.const _))
      (.add (.mul .cols (.add hg (.const _))) (.const _))) (.const _)
  exact .add (.add (.add he (.add ht (poly_adjust hg))) hg) (.const _)

theorem poly_launch (hg : Poly g) :
    Poly (fun p q => launch q (g p q)) := by
  have h := hg.add (.const 1)
  have hu := poly_vector h ((h.add h).add (.const 1))
  have hs := (h.add (((Poly.const 4).mul h).add (.const 8))).add
    ((hu.add (h.add (.const 1))).add (.const 3))
  exact .add (.add (.add hs hs) (.const _)) (.add (hg.add hg).gram (.const _))

theorem poly_advance (hg : Poly g) : Poly fun p q => advanceCost p q (g p q) := by
  have hl := poly_launch hg
  have hp : Poly (fun p q => projCost p q (launch q (g p q))) :=
    .mul (.add (.add .rows (.const _)) (.const _)) (.mul (.mul .cols .cols) (poly_pivot hl))
  exact .add hp (.mul (.add .cols .rows) (poly_update (hl.add (poly_direction hl))))

end RegularCapacity.Register
end
