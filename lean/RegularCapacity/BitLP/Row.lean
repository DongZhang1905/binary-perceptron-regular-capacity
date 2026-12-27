import RegularCapacity.BitLP.Rational

/-!
# Encoding length of a rational affine inequality
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.BitLP

open MeasureTheory Filter Topology Set
open Width
variable {ι κ α β : Type} {j k m n q t u l : ℕ} {x y : ℚ}
open Polytope Polytope.Form
variable {f g : Form α} {H K : Constraints α}

structure Line (t : ℕ) (f : Form α) : Prop where
  scalar : Small t f.offset
  components : ∀ i, Small t (f.coeff i)

theorem Line.mono (hf : Line t f) (htu : t ≤ u) : Line u f :=
  ⟨hf.scalar.mono htu,fun i => (hf.components i).mono htu⟩

theorem literal (hx : Small t x) : Line t (lit (α := α) x) :=
  ⟨hx,fun _ => zero _⟩

theorem variable_bound [DecidableEq α] (i : α) : Line 0 (coord i) := by
  refine ⟨zero _,fun j => ?_⟩
  simp only [coord]
  split
  · exact one _
  exact zero _

theorem Line.sub (hf : Line t f) (hg : Line u g) : Line (t+u+1) (minus f g) :=
  ⟨hf.scalar.sub hg.scalar,fun i => (hf.components i).sub (hg.components i)⟩

theorem Line.scale (hx : Small t x) (hf : Line u f) : Line (t+u) (times x f) :=
  ⟨hx.mul hf.scalar,fun i => hx.mul (hf.components i)⟩

theorem accumulate [Fintype β] {F : β → Form α} (h : ∀ i, Line t (F i)) :
    Line (Fintype.card β*(t+1)) (total F) :=
  ⟨sum (fun i => (h i).scalar),fun j => sum (fun i => (h i).components j)⟩

def lineLength [Fintype α] (f : Form α) :=
  size f.offset + ∑ j, size (f.coeff j)

theorem Line.length [Fintype α] (hf : Line t f) :
    lineLength f ≤ (Fintype.card α+1)*(2*t+3) := by
  unfold lineLength
  rw [add_mul,one_mul,add_comm (_ * _)]
  apply Nat.add_le_add hf.scalar.size
  simpa using (Finset.sum_le_sum (s := Finset.univ) fun j _ => (hf.components j).size)

structure ListSize (n t : ℕ) (H : Constraints α) : Prop where
  count : H.length ≤ n
  each : ∀ f ∈ H, Line t f

theorem ListSize.mono (h : ListSize n t H) (hn : n ≤ m) (ht : t ≤ u) : ListSize m u H :=
  ⟨h.count.trans hn,fun f hf => (h.each f hf).mono ht⟩

theorem ListSize.append (h : ListSize n t H) (h' : ListSize m t K) :
    ListSize (n+m) t (H ++ K) := by
  refine ⟨by rw [List.length_append];exact Nat.add_le_add h.count h'.count,?_⟩
  intro f hf
  exact (List.mem_append.mp hf).elim (h.each f) (h'.each f)

theorem packed [Fintype β] [Catalog β] {P : β → Constraints α}
    (h : ∀ i, ListSize n t (P i)) : ListSize (Fintype.card β*n) t (pack P) := by
  refine ⟨length_pack (fun i => (h i).count),?_⟩
  intro f hf
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hf
  exact (h i).each f hi

theorem equality (hf : Line t f) (hg : Line u g) : ListSize 2 (t+u+1) (equal f g) := by
  refine ⟨le_rfl,?_⟩
  simp only [equal,List.mem_cons,List.not_mem_nil,or_false]
  rintro _ (rfl|rfl)
  · exact hf.sub hg
  exact (hg.sub hf).mono (by omega)

theorem inequality (hf : Line t f) (hg : Line u g) :
    ListSize 1 (t+u+1) (below f g) :=
  ⟨le_rfl,by
    intro q hq
    rw [show q = _ from List.mem_singleton.mp hq]
    exact (hg.sub hf).mono (by omega)⟩

theorem domain [Fintype α] [DecidableEq α] [Catalog α] :
    ListSize (Fintype.card α*2) 1 (cube α) :=
  packed fun _ => (inequality (literal (zero 0)) (variable_bound _)).append
    (inequality (variable_bound _) (literal (one 0)))

def inputLength [Fintype α] (H : Constraints α) (f : Form α) :=
  ((H.map lineLength).sum + lineLength f)

theorem ListSize.length [Fintype α] (h : ListSize n t H) (hf : Line t f) :
    inputLength H f ≤ (n+1)*((Fintype.card α+1)*(2*t+3)) := by
  let e := (Fintype.card α+1)*(2*t+3)
  have hu : (H.map lineLength).sum ≤ H.length * e := by
    have he := h.each
    clear h
    induction H with
    | nil => simp
    | cons g H ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,add_mul,one_mul,add_comm _ e]
      exact Nat.add_le_add (he g (by simp)).length (ih fun x hx => he x (by simp [hx]))
  rw [inputLength,add_mul,one_mul]
  exact Nat.add_le_add (hu.trans (Nat.mul_le_mul_right e h.count)) hf.length

end RegularCapacity.BitLP
end

/-!
# Dimensions and heights for all transition constraints
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.BitLP

open MeasureTheory Filter Topology Set
open Polytope Polytope.Form FlowMatrix
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Catalog ι] [Catalog κ] {n r t : ℕ} {v : ι → ℚ} {a p : κ → ℚ}
  {x₀ : ι} {δ : ℚ} {z : ℕ → ℚ} {s w C : Fin n → ℚ}
local notation "I" => Fintype.card ι
local notation "B" => Fintype.card κ

def driftBits (i b t : ℕ) := b*(i*(t+t+1+0+1)+1)

def commonBits (i b t : ℕ) := i+t + i*(b+1) + driftBits i b t + 10

def commonRows (n i b : ℕ) := i*2+n*(i*(b*2)+i*2+i*2)

omit [Catalog κ] [Fintype κ] in
theorem source (x₀ : ι) : ListSize (I*2) 1 (start (n := n) (κ := κ) x₀) := by
  refine packed fun x => equality (variable_bound _) (literal (t := 0) (x := if x₀ = x then 1 else 0) ?_)
  split
  · exact one 0
  exact zero 0

theorem left (hp : ∀ b, Small t (p b)) (l : Fin n) :
    ListSize (I*(B*2)) (commonBits I B t) (inflow (ι := ι) p l) := by
  apply packed
  intro x
  apply packed
  intro b
  refine (equality (accumulate fun y => variable_bound _)
    (Line.scale (hp b) (variable_bound _))).mono le_rfl ?_
  unfold commonBits
  omega

omit [Catalog κ] in
theorem right (l : Fin n) (t : ℕ) :
    ListSize (I*2) (commonBits I B t) (outflow (ι := ι) (κ := κ) l) := by
  refine packed fun y => (equality (accumulate fun x =>
    accumulate fun b => variable_bound _) (variable_bound _)).mono le_rfl ?_
  unfold commonBits
  simp only [zero_add,Nat.mul_one]
  omega

omit [Catalog κ] in
theorem drift_test (hv : ∀ x, Small t (v x)) (hd : Small t δ) (l : Fin n) (r : ℕ) :
    ListSize (I*2) (commonBits I B t)
      (if r ≤ l.val then drift (κ := κ) v (2*δ) l else []) := by
  split
  · apply packed
    intro x
    let F : Entry n ι κ := total fun b => total fun y => times (v y-v x) (edge l x b y)
    have hf : Line (driftBits I B t) F :=
      accumulate fun _ => accumulate fun y => Line.scale (u := 0) ((hv y).sub (hv x)) (variable_bound _)
    have he : Small (2+t) (2*δ) := two.mul hd
    unfold commonBits
    exact ((inequality hf (Line.scale he (variable_bound _))).mono le_rfl (by omega)).append
      ((inequality (Line.scale he.neg (variable_bound _)) hf).mono le_rfl (by omega))
  exact ⟨Nat.zero_le _,by simp⟩

theorem transition_bound (hv : ∀ x, Small t (v x)) (hp : ∀ b, Small t (p b))
    (hd : Small t δ) (x₀ : ι) (r : ℕ) :
    ListSize (commonRows n I B) (commonBits I B t) (transition (n := n) v p x₀ (2*δ) r) := by
  have hs := (source (n := n) (κ := κ) x₀).mono le_rfl
    (show 1 ≤ commonBits I B t by unfold commonBits; omega)
  have hx := packed (fun l : Fin n => ((left (ι := ι) hp l).append (right l t)).append
    (drift_test (κ := κ) hv hd l r))
  rw [Fintype.card_fin] at hx
  exact hs.append hx

end RegularCapacity.BitLP
end
