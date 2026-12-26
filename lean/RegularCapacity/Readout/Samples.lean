import RegularCapacity.Readout.Code

/-!
# Available inputs and the error of a coordinatewise approximation
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Readout

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Empirical
open scoped Real
variable {k i p q : ℕ} {a b δ : ℝ} {U V : Fin k → Input k → ℝ} {c : Vec k}
  {f g : Input k → ℝ} {ε : ℝ}
variable {s : Side} {x y : Family (width k s)}

def data (w : World k) : (s : Side) → Deck k (width k s w)
  | .row => rowDeck w.2
  | .col => colDeck w.2

def read (s : Side) (f : Input k → ℝ) : Family (width k s) :=
  fun w => coord f (data w s)

def weight (a : ℝ) : Side → ℝ
  | .row => a
  | .col => 1

theorem weight_pos (ha : 0 < a) (s : Side) : 0 < weight a s := by
  cases s <;> simp [weight,ha]

theorem second (ha : 0 < a) (hf : Measurable f) (hi : MemLp f 2 (iid k)) (s : Side) :
    Dot a (read s f) (read s f) (weight a s * ∫ x, (f x)^2 ∂iid k) := by
  simp_rw [sq]
  cases s with
  | row => exact row_dot ha hf hf hi hi
  | col => rw [weight,one_mul];exact col_dot a hf hf hi hi

theorem error (ha : 0 < a) (hf : Measurable f) (hi : MemLp f 2 (iid k))
    (hg : Measurable g) (hj : MemLp g 2 (iid k)) (he : 0 < ε)
    (h : (∫ x, (f x-g x)^2 ∂iid k) < ε^2/weight a s) :
    ∀ᶠ w in atLoad k a, mag (read s g-read s f) w < ε := by
  have hl := (second ha (hf.sub hg) (hi.sub hj) s).norm
  have ht : √(weight a s * ∫ x, (f x-g x)^2 ∂iid k) < ε :=
    (Real.sqrt_lt' he).mpr (by rw [mul_comm];exact (lt_div_iff₀ (weight_pos ha s)).mp h)
  filter_upwards [hl.eventually (gt_mem_nhds ht)] with w hw
  rw [← neg_sub,mag,Pi.neg_apply,rms_neg]
  exact hw

theorem get_one (ha : 0 < a) (U V : Fin k → Input k → ℝ) (s : Side) :
    Accessible a U V (constant k s 1) := by
  have he := (second (k := k) (f := fun _ => 1) ha measurable_const (memLp_const _) s).bdd
  exact Accessible.exact (s := s) .one he

theorem get_const (ha : 0 < a) (U V : Fin k → Input k → ℝ) (s : Side) (t : ℝ) :
    Accessible a U V (constant k s t) := by
  have he := (get_one ha U V s).smul t
  rwa [show t • constant k s 1 = constant k s t by ext;simp [constant]] at he

theorem get_aux (ha : 0 < a) (U V : Fin k → Input k → ℝ) (s : Side) (j : Fin k) :
    Accessible a U V (aux s j) := by
  have hp : MeasurePreserving (fun x : Input k => x.2 j) (iid k) Smoothing.normal :=
    measurePreserving_snd.comp (tag_law j)
  have hi : MemLp (fun x : Input k => x.2 j) 2 (iid k) :=
    Smoothing.square.comp_measurePreserving hp
  have hb := (second ha hp.measurable hi s).bdd
  cases s <;> exact Accessible.exact (.aux j) hb

theorem sum {u : Fin k → Family (width k s)} (ha : 0 < a)
    (S : Finset (Fin k)) (h : ∀ j ∈ S, Accessible a U V (u j)) :
    Accessible a U V (∑ j ∈ S, u j) := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty];exact (get_one ha U V s).zero
  | @insert j S hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

end RegularCapacity.Readout
end

/-!
# Compiling a measurable nonanticipative scalar map to fixed rational operations
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Readout

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Empirical
open scoped Real
variable {k i p q : ℕ} {a b δ : ℝ} {U V : Fin k → Input k → ℝ} {c : Vec k}
  {f g : Input k → ℝ} {ε : ℝ}
variable {s : Side} {x y : Family (width k s)}

theorem read_aux (s : Side) (j : Fin k) :
    read s ((fun z : Input k => z.2 j) ∘ truncate k i) = aux s j := by
  cases s <;> rfl

theorem get_piece (ha : 0 < a)
    (h : ∀ j : Fin k, j.val < i → Accessible a U V (read s (shock j))) (hf : Piece f) :
    Accessible a U V (read s (f ∘ truncate k i)) := by
  induction hf with
  | const t => exact get_const ha U V s t
  | first j =>
    by_cases hj : j.val < i
    · have he : (fun z : Input k => z.1 j) ∘ truncate k i = shock j :=
        funext fun _ => ite_eq_left hj
      rw [he];exact h j hj
    have he : (fun z : Input k => z.1 j) ∘ truncate k i = fun _ => (0:ℝ) :=
      funext fun _ => ite_eq_right hj
    rw [he]
    exact get_const ha U V s 0
  | second j => rw [read_aux];exact get_aux ha U V s j
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | scale r _ h₁ => exact h₁.smul r
  | max _ _ h₁ h₂ => exact h₁.maximum h₂
  | min _ _ h₁ h₂ => exact h₁.minimum h₂

theorem evaluate (ha : 0 < a)
    (h : ∀ j : Fin k, j.val < i → Accessible a U V (read s (shock j)))
    (hf : Reads i f) (hi : MemLp f 2 (iid k)) :
    Accessible a U V (read s f) := by
  apply Accessible.limit (s := s) (x := read s f) (second ha hf.1 hi s).bdd
  intro ε he
  obtain ⟨g,hg,hj,hl⟩ := Readout.adapted hf hi
    (div_pos (pow_pos he 2) (weight_pos ha s))
  exact ⟨_,get_piece ha h hg,error ha hf.1 hi (hg.continuous.measurable.comp
    (truncate_meas _ _)) hj he hl⟩

end RegularCapacity.Readout
end

/-!
# Recovering the innovations by forward evaluation of matrix products
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Readout

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Empirical
open scoped Real
variable {k i p q : ℕ} {a b δ : ℝ} {U V : Fin k → Input k → ℝ} {c : Vec k}
  {f g : Input k → ℝ} {ε : ℝ}
variable {s : Side} {x y : Family (width k s)}

structure Recovered (a : ℝ) (U V : Fin k → Input k → ℝ) (j : Fin k) : Prop where
  row : Accessible a U V (s := .row) (rowDir a U j)
  column : Accessible a U V (s := .col) (colDir V j)
  row_noise : Accessible a U V (s := .row) (R j)
  col_noise : Accessible a U V (s := .col) (Empirical.C j)

theorem remove {z : Family (width k s)} (hx : Accessible a U V x) (hy : Accessible a U V y)
    (he : Close a x (z+y)) : Accessible a U V z := by
  have hz := (hx.close he.symm).sub hy
  rwa [add_sub_cancel_right] at hz

theorem recover (ha : 0 < a) (hu : Rows a b δ c U) (hv : Cols δ c V) (j : Fin k) :
    Recovered a U V j := by
  induction j using Fin.strong_induction_on with
  | h j ih =>
    have hA : Limited a (initial a U V) := limited hu hv (Nat.zero_le _)
    have hr : Accessible a U V (s := .row) (rowDir a U j) :=
      (evaluate (s := .row) ha (fun l hl => (ih l hl).row_noise)
        (hu.reads j) (hu.square j)).smul (√a)⁻¹
    have hp : Accessible a U V (s := .col)
        (∑ l ∈ Finset.univ.filter (· < j), backCoeff a U l j • colDir V l) := by
      apply sum ha
      intro l hl
      exact (ih l (Finset.mem_filter.mp hl).2).column.smul _
    have hc : Accessible a U V (s := .col) (Empirical.C j) :=
      remove (hr.transpose hA) hp (backward ha hu hv j)
    have haux (l : Fin k) (hl : l.val < j.val+1) :
        Accessible a U V (s := .col) (read .col (shock l)) := by
      rcases (show l ≤ j from Nat.le_of_lt_succ hl).eq_or_lt with rfl|he
      · exact hc
      exact (ih l he).col_noise
    have hcol : Accessible a U V (s := .col) (colDir V j) :=
      evaluate ha haux (hv.reads j).reads (hv.square j)
    exact ⟨hr,hcol,remove (hcol.action hA) (hr.smul _) (forward ha hu hv j),hc⟩

theorem initialized (ha : 0 < a) (hu : Rows a b δ c U) (hv : Cols δ c V) :
    Accessible a U V (s := .col) (ideal δ V) := by
  unfold ideal
  apply sum ha
  intro j _
  exact (recover ha hu hv j).column.smul _

end RegularCapacity.Readout
end
