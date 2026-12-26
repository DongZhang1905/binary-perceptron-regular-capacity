import RegularCapacity.Register.Initial

/-!
# Replacing a variable list of constraints by a fixed traversal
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

def keepRows (U : Extension.Mat p q) (R : Finset (Fin p)) : Extension.Mat p q :=
  of fun i j => if i ∈ R then U i j else 0

theorem keep_size {U : Extension.Mat p q} (hu : MatrixSize t U) (R : Finset (Fin p)) :
    MatrixSize t (keepRows U R) :=
  Sized.keep hu fun ij => by simp only [keepRows,of_apply]; split <;> simp

theorem keep_iff (U : Extension.Mat p q) (R : Finset (Fin p)) (x y : Vec q) :
    Minor.Test (tests (keepRows U R) x Finset.univ) y ↔ Minor.Test (tests U x R) y := by
  have he (i : Fin p) (h : i ∈ R) : keepRows U R i = U i := by
    funext j;simp [keepRows,h]
  constructor
  · intro h u hu
    rcases List.mem_cons.mp hu with rfl|hu
    · exact h _ List.mem_cons_self
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu
    rw [← he i ((Finset.mem_sort _).mp hi)]
    exact h _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,(Finset.mem_sort _).mpr
      (Finset.mem_univ _),rfl⟩))
  intro h u hu
  rcases List.mem_cons.mp hu with rfl|hu
  · exact h _ List.mem_cons_self
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
  by_cases hr : i ∈ R
  · rw [he i hr]
    exact h _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,(Finset.mem_sort _).mpr hr,rfl⟩))
  have hz : keepRows U R i = 0 := by funext j;simp [keepRows,hr]
  rw [hz,zero_dotProduct]

theorem same {l l' : List (Vec q)} (S : Finset (Fin q))
    (he : ∀ y, Minor.Test l y ↔ Minor.Test l' y) :
    reduce S l = reduce S l' := by
  have hl (x : Vec q) := Minor.fixed (l := l) (reduced_support S l' x)
    ((he _).mpr (fun _ hu => reduced_null S l' hu x))
  have hr (x : Vec q) := Minor.fixed (l := l') (reduced_support S l x)
    ((he _).mp (fun _ hu => reduced_null S l hu x))
  funext x i
  rw [← dot_unit i (reduce S l x),← dot_unit i (reduce S l' x),
    ← hr x,(reduced S l').symm,(reduced S l).symm,hl,(reduced S l').symm]

theorem keep_project (U : Extension.Mat p q) (R : Finset (Fin p))
    (x : Vec q) (S : Finset (Fin q)) :
    project (keepRows U R) x S Finset.univ = project U x S R :=
  same S (keep_iff U R x)

end RegularCapacity.Register
end

/-!
# Computing the projection matrix a pivot at a time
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

def pivotCost (q t : ℕ) :=
  let m := vector q t t
  let d := vector q m m
  t+(m+d+2+m+1)+1

theorem poly_pivot {g : ℕ → ℕ → ℕ} (hg : Poly g) :
    Poly fun p q => pivotCost q (g p q) := by
  simp only [pivotCost,vector]
  repeat' first | assumption | exact Poly.cols | apply Poly.const | apply Poly.add | apply Poly.mul

theorem pivot_cost (hp : ArrayCost A t P) (hx : Batch A t X) :
    ArrayCost A (pivotCost q t) (fun ω => pivot (X ω) (P ω)) := by
  have hv := hp.mv hx
  exact fun i j => (hp i j).sub (((hv j).div hv.energy).mul (hv i))

theorem diagonal (hS : ∀ i, Test A t (fun ω => i ∈ S ω)) (ht : 1 ≤ t) :
    ArrayCost A t (fun ω => Minor.columns (mask (S ω))) := by
  intro i j
  by_cases h : i = j
  · subst j
    exact Expr.congr (hS i) fun ω => by simp [flag,Minor.columns,mask,Color.unit]
  exact ((zero A).mono ht).congr fun ω => by simp [Minor.columns,mask,Color.unit,Pi.single_apply,h]

theorem pivot_ge (q t : ℕ) : t ≤ pivotCost q t := by simp only [pivotCost];omega

def values (l : List (Ω → Vec q)) (ω : Ω) := l.map (fun f => f ω)

theorem scanning (hS : ∀ i, Test A t (fun ω => i ∈ S ω)) (ht : 1 ≤ t)
    (hu : u+1 ≤ t) (l : List (Ω → Vec q)) (hl : ∀ f ∈ l, Batch A t f)
    (hs : ∀ ω i, MatrixSize u (eliminate (S ω) ((values l ω).drop i))) :
    ∃ B, Run A ((l.length+1)*(q*q*pivotCost q t)) B ∧
      Have B (fun ω => eliminate (S ω) (values l ω)) := by
  induction l with
  | nil =>
    simp only [List.length_nil,zero_add,one_mul]
    exact ((diagonal hS ht).mono (pivot_ge q t)).save
  | cons x l ih =>
    obtain ⟨B,hB,h⟩ := ih (fun f hf => hl f (List.mem_cons_of_mem _ hf))
      (fun ω i => by simpa only [values,List.map_cons,List.drop_succ_cons] using hs ω (i+1))
    have hh := h.read (t := u) fun ω => by
      simpa only [values,List.map_cons,List.drop_succ_cons,List.drop_zero] using hs ω 1
    obtain ⟨C,hC,hg⟩ := (pivot_cost (hh.mono hu)
      ((hl x List.mem_cons_self).extend hB.subset)).save
    exact ⟨C,by rw [List.length_cons,Nat.succ_mul];exact hB.then_do hC,hg⟩

end RegularCapacity.Register
end

/-!
# Uniform cost of the projection for input-dependent sets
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

def rowList (U : Ω → Extension.Mat p q) (X : Ω → Vec q) :=
  X :: (Finset.univ.sort (α := Fin p) (· ≤ ·)).map (fun i ω => U ω i)

theorem values_eq (U : Ω → Extension.Mat p q) (X : Ω → Vec q) (ω : Ω) :
    values (rowList U X) ω = tests (U ω) (X ω) Finset.univ := by
  simp [values,rowList,tests,Function.comp_def]

theorem row_length (U : Ω → Extension.Mat p q) (X : Ω → Vec q) :
    (rowList U X).length = p+1 := by simp [rowList]

theorem row_cost (ha : ArrayCost A t U) (hx : Batch A t X) (f : Ω → Vec q)
    (hf : f ∈ rowList U X) : Batch A t f := by
  rcases List.mem_cons.mp hf with rfl|hf
  · exact hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hf
  exact ha.row i

def proj (U : Ω → Extension.Mat p q) (X : Ω → Vec q) (S : Ω → Finset (Fin q))
    (R : Ω → Finset (Fin p)) (ω : Ω) :=
  Minor.columns (project (U ω) (X ω) (S ω) (R ω))

def projCost (p q t : ℕ) := (p+1+1)*(q*q*pivotCost q t)

theorem project_cost (ha : ArrayCost A t U) (hx : Batch A t X)
    (hr : ∀ i, Test A t (fun ω => i ∈ R ω)) (hs : ∀ i, Test A t (fun ω => i ∈ S ω))
    (hA : ∀ ω, MatrixSize u (U ω)) (hX : ∀ ω, Sized u (X ω))
    (hu : bits q (u+u)+1 ≤ n) (ht : t+t+3 ≤ n) :
    ∃ B, Run A (projCost p q n) B ∧ Have B (proj U X S R) := by
  let H (ω : Ω) := keepRows (U ω) (R ω)
  have hm : ArrayCost A n H := fun i j => (((hr i).ite (ha i j) (zero _)).mono ht).congr
    fun ω => by by_cases hh : i ∈ R ω <;> simp [H,keepRows,hh]
  have hh (ω : Ω) (i : ℕ) :
      MatrixSize (bits q (u+u)) (eliminate (S ω) ((values (rowList H X) ω).drop i)) := by
    rw [values_eq]
    exact pivot_size (keep_size (hA ω) _) (hX ω) _ _ _
  obtain ⟨B,hb,hg⟩ := scanning (fun i => (hs i).mono (by omega)) (by omega) hu
    (rowList H X) (row_cost hm (hx.mono (by omega))) hh
  rw [row_length] at hb
  refine ⟨B,hb,?_⟩
  have he : (fun ω => eliminate (S ω) (values (rowList H X) ω)) = proj U X S R := by
    funext ω
    rw [values_eq,eliminate_eq,proj,← keep_project (U ω) (R ω)]
    rfl
  rw [he] at hg;exact hg

end RegularCapacity.Register
end
