import RegularCapacity.RationalGame.Mesh

/-!
# Finite linear inequalities with rational coefficients
-/
set_option autoImplicit false
section
namespace RegularCapacity.Polytope

open MeasureTheory Filter Topology Set
variable {α β γ : Type} {n : ℕ}
open scoped BigOperators

/-- A row of the constraint matrix, with the constant term on the left. -/
structure Form (α : Type) where
  offset : ℚ
  coeff : α → ℚ

namespace Form
variable {f g : Form α} {i : α} {r : ℚ}

def lit (r : ℚ) : Form α := ⟨r,fun _ => 0⟩

def coord [DecidableEq α] (i : α) : Form α := ⟨0,fun j => if i = j then 1 else 0⟩

def plus (f g : Form α) : Form α := ⟨f.offset + g.offset,fun j => f.coeff j + g.coeff j⟩

def minus (f g : Form α) : Form α := ⟨f.offset - g.offset,fun j => f.coeff j - g.coeff j⟩

def times (r : ℚ) (f : Form α) : Form α := ⟨r * f.offset,fun j => r * f.coeff j⟩

def total [Fintype β] (f : β → Form α) : Form α :=
  ⟨∑ i, (f i).offset,fun j => ∑ i, (f i).coeff j⟩

variable [Fintype α] (x : α → ℝ)

noncomputable def ev (x : α → ℝ) (f : Form α) : ℝ :=
  f.offset + ∑ i, f.coeff i * x i

def run (y : α → ℚ) (f : Form α) := f.offset + ∑ i, f.coeff i * y i

@[simp] theorem run_eq (y : α → ℚ) (f : Form α) :
    (run y f:ℝ) = ev (fun i => (y i:ℝ)) f := by simp [run,ev]

@[simp] theorem ev_lit (r : ℚ) : ev x (lit r) = r := by simp [ev,lit]

@[simp] theorem ev_coord [DecidableEq α] (i : α) : ev x (coord i) = x i := by
  simp [ev,coord,apply_ite (Rat.cast : ℚ → ℝ)]

@[simp] theorem ev_plus (f g : Form α) : ev x (plus f g) = ev x f + ev x g := by
  simp only [ev,plus,Rat.cast_add,add_mul,Finset.sum_add_distrib]
  ring

@[simp] theorem ev_minus (f g : Form α) : ev x (minus f g) = ev x f - ev x g := by
  simp only [ev,minus,Rat.cast_sub,sub_mul,Finset.sum_sub_distrib]
  ring

@[simp] theorem ev_times (r : ℚ) (f : Form α) : ev x (times r f) = (r:ℝ) * ev x f := by
  simp only [ev,times,Rat.cast_mul,mul_add,mul_assoc,Finset.mul_sum]

@[simp] theorem ev_total [Fintype β] (f : β → Form α) :
    ev x (total f) = ∑ i, ev x (f i) := by
  simp only [ev,total,Rat.cast_sum,Finset.sum_mul,Finset.sum_add_distrib]
  rw [Finset.sum_comm]

end Form

abbrev Constraints (α : Type) := List (Form α)

def Meets [Fintype α] (H : Constraints α) (x : α → ℝ) := ∀ f ∈ H, 0 ≤ f.ev x

def equal (f g : Form α) : Constraints α := [f.minus g,g.minus f]

def below (f g : Form α) : Constraints α := [g.minus f]

@[simp] theorem meets_append [Fintype α] {x : α → ℝ} {H K : Constraints α} :
    Meets (H ++ K) x ↔ Meets H x ∧ Meets K x := by simp [Meets,or_imp,forall_and]

@[simp] theorem meets_equal [Fintype α] {x : α → ℝ} {f g : Form α} :
    Meets (equal f g) x ↔ f.ev x = g.ev x := by
  simp [equal,Meets,sub_nonneg,le_antisymm_iff,and_comm]

@[simp] theorem meets_below [Fintype α] {x : α → ℝ} {f g : Form α} :
    Meets (below f g) x ↔ f.ev x ≤ g.ev x := by simp [below,Meets]

end RegularCapacity.Polytope
end

/-!
# Constructing finite lists of constraints and their cube bounds
-/
set_option autoImplicit false
section
namespace RegularCapacity.Polytope

open MeasureTheory Filter Topology Set
variable {α β γ : Type} {n : ℕ}
open scoped BigOperators

class Catalog (α : Type) where
  items : List α
  covers : ∀ i, i ∈ items
  distinct : items.Nodup

def keys (α : Type) [Catalog α] := Catalog.items (α := α)

@[simp] theorem mem_keys [Catalog α] (i : α) : i ∈ keys α := Catalog.covers _

instance (n : ℕ) : Catalog (Fin n) where
  items := List.finRange n
  covers := List.mem_finRange
  distinct := List.nodup_finRange n

instance [Catalog α] : Catalog (Option α) where
  items := none :: (keys α).map some
  covers i := by cases i <;> simp
  distinct := List.nodup_cons.mpr
    ⟨by simp,List.Nodup.map (Option.some_injective _) (Catalog.distinct (α := α))⟩

instance [Catalog α] [Catalog β] : Catalog (α ⊕ β) where
  items := (keys α).map Sum.inl ++ (keys β).map Sum.inr
  covers i := by cases i <;> simp
  distinct := by
    rw [List.nodup_append]
    exact ⟨List.Nodup.map Sum.inl_injective (Catalog.distinct (α := α)),
      List.Nodup.map Sum.inr_injective (Catalog.distinct (α := β)),
      by intro x hx; cases x <;> simp_all⟩

instance [Catalog α] [Catalog β] : Catalog (α × β) where
  items := (keys α).product (keys β)
  covers i := List.mem_product.mpr ⟨mem_keys i.1,mem_keys i.2⟩
  distinct := List.Nodup.product (Catalog.distinct (α := α)) (Catalog.distinct (α := β))

theorem keys_length (α : Type) [Catalog α] [Fintype α] : (keys α).length = Fintype.card α := by
  classical
  have he : (keys α).toFinset = Finset.univ := by ext; simp
  rw [← List.toFinset_card_of_nodup (show (keys α).Nodup from Catalog.distinct)]
  exact congrArg Finset.card he

def pack [Catalog β] (p : β → Constraints α) := (keys β).flatMap p

@[simp] theorem meets_pack [Fintype α] [Catalog β] {x : α → ℝ} {p : β → Constraints α} :
    Meets (pack p) x ↔ ∀ i, Meets (p i) x := by
  simp only [pack,Meets,List.mem_flatMap,mem_keys,true_and]
  exact ⟨fun h i f hf => h f ⟨i,hf⟩,fun h f ⟨i,hi⟩ => h i f hi⟩

theorem length_pack [Fintype β] [Catalog β] {p : β → Constraints α} {k : ℕ}
    (hp : ∀ i, (p i).length ≤ k) : (pack p).length ≤ Fintype.card β * k := by
  rw [pack,← keys_length]
  generalize keys β = xs
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,add_mul,one_mul]
    exact (Nat.add_le_add (hp a) ih).trans_eq (add_comm _ _)

open Form

def cube (α : Type) [DecidableEq α] [Catalog α] : Constraints α :=
  pack fun i => below (lit 0) (coord i) ++ below (coord i) (lit 1)

@[simp] theorem meets_cube [DecidableEq α] [Fintype α] [Catalog α] {x : α → ℝ} :
    Meets (cube α) x ↔ ∀ i, x i ∈ Icc (0:ℝ) 1 := by simp [cube]

variable [Fintype α]

structure Opt (H : Constraints α) (c : Form α) (z : α → ℚ) : Prop where
  feasible : Meets H (fun i => (z i:ℝ))
  minimum : ∀ x, Meets H x → (c.run z:ℝ) ≤ c.ev x

/-- A linear optimizer minimizes over the cube and is used only on feasible instances. -/
def Optimizes [DecidableEq α] [Catalog α]
    (solve : Constraints α → Form α → α → ℚ) :=
  ∀ H c, (∃ x, Meets (H ++ cube α) x) → Opt (H ++ cube α) c (solve H c)

end RegularCapacity.Polytope
end
