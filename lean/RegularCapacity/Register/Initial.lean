import RegularCapacity.Register.Scalar

/-!
# Compiling the fixed initializer without an assumption on its coefficients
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
open Readout Precision
variable {E : Ω → Tape k p q} {s : Side} {r H J : ℕ} {α β δ θ : Wire Ω}

def initial (p q t : ℕ) : {s : Side} → Code k s → ℕ
  | _, .one => 1
  | _, .aux _ => t
  | _, .add a b => initial p q t a + initial p q t b + 1
  | _, .scale r a => r.num.natAbs + r.den + 1 + initial p q t a + 1
  | _, .pos a => 2*initial p q t a + 3
  | _, .mul a => q*(t+initial p q t a+1+1)+1
  | _, .trans a => p*(t+initial p q t a+1+1)+1

theorem initial_poly {g : ℕ → ℕ → ℕ} (hg : Poly g) (c : Code k s) :
    Poly fun p q => initial p q (g p q) c := by
  induction c with
  | one => exact .const _
  | aux => exact hg
  | add _ _ h i => exact .add (.add h i) (.const _)
  | scale _ _ h => exact .add (.add (.const _) h) (.const _)
  | pos _ h => exact .add (.mul (.const _) h) (.const _)
  | mul _ h => exact .add (.mul .cols (.add (.add (.add hg h) (.const _)) (.const _))) (.const _)
  | trans _ h => exact .add (.mul .rows (.add (.add (.add hg h) (.const _)) (.const _))) (.const _)

theorem init (ha : ArrayCost A t U)
    (he : ∀ s j, Batch A t (fun ω => seed (E ω) s j)) (c : Code k s) :
    Batch A (initial p q t c) (fun ω => eval (E ω) (U ω) c) := by
  induction c with
  | one => exact fun _ => Register.one _
  | aux j => exact he _ j
  | add _ _ h i => exact h.add i
  | scale r _ h => exact h.scale (.literal (Width.rat r))
  | pos _ h => exact h.relu
  | mul _ h => exact ha.mv h
  | trans _ h => exact ha.trans.mv h

theorem sign_init (ha : ArrayCost A t U)
    (he : ∀ s j, Batch A t (fun ω => seed (E ω) s j)) (c : Code k .col) :
    ∃ B, Run A (q*(initial p q t c+5)) B ∧ All B (fun ω => roundedSigns c (E ω) (U ω)) :=
  (init ha he c).sign.save_vec

end RegularCapacity.Register
end

/-!
# Each descent is one bounded computation on the previous state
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
open Readout Precision
variable {E : Ω → Tape k p q} {s : Side} {r H J : ℕ} {α β δ θ : Wire Ω}

def mixCost (t u m : ℕ) := (1+m+1+t+1)+(m+u+1)+1
def vector (q t u : ℕ) := q*(t+u+1+1)+1
def deficitCost (q t : ℕ) := 2*(t+vector q t (mixCost t t t)+1)+3
def correctionCost (p q t : ℕ) :=
  let s := deficitCost q t
  let pred := vector p s s + (t+t+1)+3
  let vertex := vector p t s + 5
  pred+t+mixCost t vertex t+2

theorem next (ha : ArrayCost A t U) (hv : Batch A t V) (hx : Batch A t X)
    (hb : Expr A t x) (ht : Expr A t θ) (hα : Expr A t α) (hd : Expr A t δ) :
    Batch A (correctionCost p q t) (fun ω =>
      Repair.next (U ω) (V ω) (x ω) (θ ω) (α ω) (δ ω) (X ω)) := by
  have hs := (hv.mix hx ht).short ha hb
  have h := hs.energy.lt hd.sq
  have hg := (ha.trans.mv hs).sign
  exact h.branch hx (hx.mix hg hα)

theorem descent_poly {g : ℕ → ℕ → ℕ} (hg : Poly g) :
    Poly fun p q => correctionCost p q (g p q) := by
  simp only [correctionCost,deficitCost,vector,mixCost]
  repeat' first | assumption | exact Poly.rows | exact Poly.cols | apply Poly.const | apply Poly.add | apply Poly.mul

theorem descend (ha : ArrayCost A t U) (hv : Batch A t V) (hb : Expr A t x)
    (ht : Expr A t θ) (hα : Expr A t α) (hd : Expr A t δ) (h₀ : All A V) (n : ℕ)
    (hsize : ∀ i < n, ∀ ω, Sized u
      (Repair.iterate (U ω) (V ω) (x ω) (θ ω) (α ω) (δ ω) i)) (hu : u+1 ≤ t) :
    ∃ B, Run A (n*(q*correctionCost p q t)) B ∧
      All B (fun ω => Repair.iterate (U ω) (V ω) (x ω) (θ ω) (α ω) (δ ω) n) := by
  apply Run.loop (Ready := fun i B => All B (fun ω =>
    Repair.iterate (U ω) (V ω) (x ω) (θ ω) (α ω) (δ ω) i)) h₀
  intro i hi B hB h
  have hy := (h.read (hsize i hi)).mono hu
  simp only [Repair.iterate]
  exact (Register.next (ha.extend hB) (hv.extend hB) hy (hb.extend hB) (ht.extend hB)
    (hα.extend hB) (hd.extend hB)).save_vec

end RegularCapacity.Register
end

/-!
# The final mixture and the complete correction cost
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
open Readout Precision
variable {E : Ω → Tape k p q} {s : Side} {r H J : ℕ} {α β δ θ : Wire Ω}

def base (s : Routine k) (q u : ℕ) := u + s.W + q + s.H + s.r + 6

def repairCost (s : Routine k) (p q u : ℕ) :=
  let b := base s q u
  s.J*q^2*(q*correctionCost p q b) + q*mixCost b b b

theorem repair_poly {g : ℕ → ℕ → ℕ} (hg : Poly g) (s : Routine k) :
    Poly fun p q => repairCost s p q (g p q) := by
  have hh : Poly (fun p q => base s q (g p q)) :=
    .add (.add (.add (.add (.add hg (.const _)) .cols) (.const _)) (.const _)) (.const _)
  have h := descent_poly hh
  have hm := ((((Poly.const 1).add hh).add (.const 1)).add hh).add (.const 1)
  have ht := (hm.add ((hh.add hh).add (.const 1))).add (.const 1)
  exact .add (.mul (.mul (.const _) (.pow 2 .cols)) (.mul .cols h)) (.mul .cols ht)

theorem correct (s : Routine k) (ha : ArrayCost A (u+1) U)
    (hv : All A V) (hz : ∀ ω, Sized 0 (V ω))
    (h : ∀ ω, Correction u s (U ω) (V ω)) :
    ∃ B, Run A (repairCost s p q u) B ∧
      All B (fun ω => shift s.r s.H s.W s.J (U ω) (V ω)) := by
  let b := base s q u
  have hu : u+1 ≤ b := by unfold b base;omega
  have hx : Batch A b V := (hv.read hz).mono (by omega)
  have hd : Expr A b (fun _ => 1/(s.r:ℝ)) :=
    (Expr.literal (Width.one.div (Width.nat s.r))).mono (by unfold b base;omega)
  have ht : Expr A b (fun _ => 1/(s.H:ℝ)) :=
    (Expr.literal (Width.one.div (Width.nat s.H))).mono (by unfold b base;omega)
  have hα : Expr A b (fun _ => 1/(s.W*(q:ℝ))) :=
    (Expr.literal (Width.one.div ((Width.nat s.W).mul (Width.nat q)))).mono
      (by unfold b base;omega)
  have hb : Expr A b (fun _ => 4/(s.r:ℝ)) :=
    (Expr.literal (four.div (Width.nat s.r))).mono (by unfold b base;omega)
  obtain ⟨B,hB,hg⟩ := descend (ha.mono hu) hx hb ht hα hd hv (s.J*q^2)
    (fun i hi ω => (h ω i hi.le).1) hu
  have hy := (hg.read (t := u) (fun ω => (h ω _ le_rfl).1)).mono hu
  obtain ⟨C,hC,hi⟩ := ((hx.extend hB.subset).mix hy (ht.extend hB.subset)).save_vec
  exact ⟨C,hB.then_do hC,hi⟩

end RegularCapacity.Register
end
