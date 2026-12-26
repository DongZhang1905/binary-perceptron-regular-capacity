import RegularCapacity.Width.Traces

/-!
# Exact rational expressions with a charged width for each leaf
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Register

open MeasureTheory Filter Topology Set
open Width Matrix Spectral Sampling Replacement Obstruction Repair Color Minor
open scoped Real
variable {Ω ι κ : Type} {p q t u n m k d j i r : ℕ} {a b : ℝ}

abbrev Wire (Ω : Type) := Ω → ℝ
abbrev Bank (Ω : Type) := Set (Wire Ω)

inductive Expr (A : Bank Ω) : ℕ → Wire Ω → Prop
  | read {t : ℕ} {x : Wire Ω} : x ∈ A → (∀ ω, Fits t (x ω)) → Expr A (t+1) x
  | literal {t : ℕ} {a : ℝ} : Fits t a → Expr A (t+1) (fun _ => a)
  | neg {t : ℕ} {x : Wire Ω} : Expr A t x → Expr A (t+1) (fun ω => -x ω)
  | inv {t : ℕ} {x : Wire Ω} : Expr A t x → Expr A (t+1) (fun ω => (x ω)⁻¹)
  | floor {t : ℕ} {x : Wire Ω} : Expr A t x → Expr A (t+1) (fun ω => (⌊x ω⌋:ℝ))
  | add {t u : ℕ} {x y : Wire Ω} : Expr A t x → Expr A u y → Expr A (t+u+1) (fun ω => x ω + y ω)
  | sub {t u : ℕ} {x y : Wire Ω} : Expr A t x → Expr A u y → Expr A (t+u+1) (fun ω => x ω - y ω)
  | mul {t u : ℕ} {x y : Wire Ω} : Expr A t x → Expr A u y → Expr A (t+u+1) (fun ω => x ω * y ω)
  | choose {t u n m : ℕ} {x y z v : Wire Ω} : Expr A t x → Expr A u y → Expr A n z → Expr A m v →
      Expr A (t+u+n+m+1) (fun ω => if x ω ≤ y ω then z ω else v ω)
  | mono {t u : ℕ} {x : Wire Ω} : Expr A t x → t ≤ u → Expr A u x

end RegularCapacity.Register
end

/-!
# Every expression has rational values of bounded height
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Register

open MeasureTheory Filter Topology Set
open Width Matrix Spectral Sampling Replacement Obstruction Repair Color Minor
open scoped Real
variable {Ω ι κ : Type} {p q t u n m k d j i r : ℕ} {a b : ℝ}
variable {A B C : Bank Ω} {x y z v : Wire Ω}

theorem Expr.fits (h : Expr A t x) (ω : Ω) : Fits t (x ω) := by
  induction h with
  | read _ h => exact (h ω).mono (Nat.le_succ _)
  | literal h => exact h.mono (Nat.le_succ _)
  | neg _ h => exact h.neg.mono (Nat.le_succ _)
  | inv _ h => exact h.inv.mono (Nat.le_succ _)
  | floor _ h => exact Sized.floor h
  | add _ _ h g => exact h.add g
  | sub _ _ h g => exact h.sub g
  | mul _ _ h g => exact (h.mul g).mono (Nat.le_succ _)
  | choose _ _ _ _ _ _ h g =>
    dsimp only
    split
    · exact h.mono (by omega)
    exact g.mono (by omega)
  | mono _ hh h => exact h.mono hh

theorem Expr.extend (h : Expr A t x) (hA : A ⊆ B) : Expr B t x := by
  induction h with
  | read ha hf => exact .read (hA ha) hf
  | literal h => exact .literal h
  | neg _ h => exact .neg h
  | inv _ h => exact .inv h
  | floor _ h => exact .floor h
  | add _ _ h g => exact .add h g
  | sub _ _ h g => exact .sub h g
  | mul _ _ h g => exact .mul h g
  | choose _ _ _ _ h i j l => exact .choose h i j l
  | mono _ hh h => exact .mono h hh

theorem Expr.congr (h : Expr A t x) (he : ∀ ω, x ω = y ω) : Expr A t y :=
  (funext he : x = y) ▸ h

theorem Expr.rat (h : Expr A t x) (ω : Ω) :
    ∃ z : ℤ, ∃ D : ℕ, 0 < D ∧ (D:ℝ) ≤ 2^t ∧ |(z:ℝ)| ≤ 2^t ∧ x ω = (z:ℝ)/D := by
  obtain ⟨D,hD,hd,he⟩ := h.fits ω
  obtain ⟨⟨z,hz⟩,hb⟩ := he ()
  exact ⟨z,D,hD,hd,hz ▸ hb,(eq_div_iff (by positivity : (D:ℝ) ≠ 0)).mpr hz⟩

end RegularCapacity.Register
end

/-!
# Register assignments, sharing and composition
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Register

open MeasureTheory Filter Topology Set
open Width Matrix Spectral Sampling Replacement Obstruction Repair Color Minor
open scoped Real
variable {Ω ι κ : Type} {p q t u n m k d j i r : ℕ} {a b : ℝ}
variable {A B C : Bank Ω} {x y z v : Wire Ω}

inductive Run (A : Bank Ω) : ℕ → Bank Ω → Prop
  | nil : Run A 0 A
  | store {n t : ℕ} {B : Bank Ω} {x : Wire Ω} :
      Run A n B → Expr B t x → Run A (n+t) (insert x B)
  | relax {n t : ℕ} {B : Bank Ω} : Run A n B → n ≤ t → Run A t B

theorem Run.subset (h : Run A t B) : A ⊆ B := by
  induction h with
  | nil => exact Set.Subset.rfl
  | store _ _ ih => exact ih.trans (subset_insert _ _)
  | relax _ _ ih => exact ih

theorem Run.then_do (h : Run A t B) (g : Run B u C) : Run A (t+u) C := by
  induction g with
  | nil => exact h
  | store _ he ih => rw [← Nat.add_assoc];exact ih.store he
  | relax _ hb ih => exact ih.relax (Nat.add_le_add_left hb _)

theorem Run.fits (h : Run A t B) (hx : x ∈ B) (hx' : x ∉ A) (ω : Ω) : Fits t (x ω) := by
  induction h with
  | nil => exact False.elim (hx' hx)
  | store _ he ih =>
    rcases Set.mem_insert_iff.mp hx with rfl|hx
    · exact (he.fits _).mono (Nat.le_add_left _ _)
    exact (ih hx).mono (Nat.le_add_right _ _)
  | relax _ hb ih => exact (ih hx).mono hb

def All (A : Bank Ω) (f : Ω → ι → ℝ) := ∀ i, (fun ω => f ω i) ∈ A
def Have (A : Bank Ω) (f : Ω → Extension.Mat p q) :=
  ∀ i j, (fun ω => f ω i j) ∈ A

def Batch (A : Bank Ω) (t : ℕ) (f : Ω → ι → ℝ) :=
  ∀ i, Expr A t (fun ω => f ω i)

def ArrayCost (A : Bank Ω) (t : ℕ) (f : Ω → Extension.Mat p q) :=
  ∀ i j, Expr A t (fun ω => f ω i j)

variable {f g : Ω → ι → ℝ} {U : Ω → Extension.Mat p q}

theorem All.extend (h : All A f) (he : A ⊆ B) : All B f := fun _ => he (h _)
theorem Have.extend (h : Have A U) (he : A ⊆ B) : Have B U := fun _ _ => he (h _ _)
theorem Batch.extend (h : Batch A t f) (he : A ⊆ B) : Batch B t f := fun _ => (h _).extend he
theorem ArrayCost.extend (h : ArrayCost A t U) (he : A ⊆ B) : ArrayCost B t U :=
  fun _ _ => (h _ _).extend he

theorem All.read (h : All A f) (hs : ∀ ω, Sized t (f ω)) : Batch A (t+1) f :=
  fun i => .read (h i) fun ω => (hs ω).get i

theorem Have.read (h : Have A U) (hs : ∀ ω, MatrixSize t (U ω)) : ArrayCost A (t+1) U :=
  fun i j => .read (h i j) fun ω => Sized.get (hs ω) (i,j)

theorem Batch.mono (h : Batch A t f) (he : t ≤ u) : Batch A u f := fun _ => (h _).mono he
theorem ArrayCost.mono (h : ArrayCost A t U) (he : t ≤ u) : ArrayCost A u U :=
  fun _ _ => (h _ _).mono he
theorem Batch.congr (h : Batch A t f) (he : ∀ ω i, f ω i = g ω i) : Batch A t g :=
  fun i => (h i).congr fun ω => he ω i

end RegularCapacity.Register
end

/-!
# Writing finite arrays and chaining assignments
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

theorem Batch.assign (h : Batch A t f) (I : Finset ι) :
    ∃ B, Run A (I.card*t) B ∧ ∀ i ∈ I, (fun ω => f ω i) ∈ B := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨A,by rw [Finset.card_empty,zero_mul];exact .nil,by simp⟩
  | @insert i I hi ih =>
    obtain ⟨B,hb,hg⟩ := ih
    refine ⟨insert (fun ω => f ω i) B,?_,fun j hj => ?_⟩
    · rw [Finset.card_insert_of_notMem hi,Nat.succ_mul]
      exact hb.store ((h i).extend hb.subset)
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact Set.mem_insert _ _
    exact Set.mem_insert_of_mem _ (hg j hj)

theorem Batch.save [Fintype ι] (h : Batch A t f) :
    ∃ B, Run A (Fintype.card ι*t) B ∧ All B f := by
  obtain ⟨B,hb,hg⟩ := h.assign Finset.univ
  exact ⟨B,hb,fun i => hg i (Finset.mem_univ _)⟩

theorem Batch.save_vec (h : Batch A t X) : ∃ B, Run A (q*t) B ∧ All B X := by
  simpa only [Fintype.card_fin] using h.save

theorem ArrayCost.save (h : ArrayCost A t U) : ∃ B, Run A (p*q*t) B ∧ Have B U := by
  have hv : Batch A t (fun ω (ij : Fin p × Fin q) => U ω ij.1 ij.2) := fun ij => h _ _
  obtain ⟨B,hb,hg⟩ := hv.save
  exact ⟨B,by simpa only [Fintype.card_prod,Fintype.card_fin] using hb,fun i j => hg (i,j)⟩

theorem save_pair (hx : Batch A t X) (hw : Batch A t W) :
    ∃ B, Run A ((q+p)*t) B ∧ All B X ∧ All B W := by
  obtain ⟨B,hb,hg⟩ := hx.save_vec
  obtain ⟨C,hc,hi⟩ := (hw.extend hb.subset).save_vec
  exact ⟨C,by rw [add_mul];exact hb.then_do hc,hg.extend hc.subset,hi⟩

theorem Run.loop {Ready : ℕ → Bank Ω → Prop}
    (h₀ : Ready 0 A) (n t : ℕ)
    (hs : ∀ j < n, ∀ B, A ⊆ B → Ready j B →
      ∃ C, Run B t C ∧ Ready (j+1) C) :
    ∃ B, Run A (n*t) B ∧ Ready n B := by
  induction n with
  | zero => exact ⟨A,by rw [zero_mul];exact .nil,h₀⟩
  | succ n ih =>
    obtain ⟨B,hb,hr⟩ := ih fun j hj => hs j (by omega)
    obtain ⟨C,hc,hg⟩ := hs n (by omega) B hb.subset hr
    exact ⟨C,by rw [Nat.succ_mul];exact hb.then_do hc,hg⟩

end RegularCapacity.Register
end
