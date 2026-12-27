import RegularCapacity.Polytope.Forms

/-!
# Rational elimination of one coordinate along an active constraint
-/
set_option autoImplicit false
section
namespace RegularCapacity.Polytope

open MeasureTheory Filter Topology Set
open Form
variable {α : Type} [Fintype α] [DecidableEq α]
  {H : Constraints α} {i : α} {f p c : Form α} {x : α → ℝ} {js : List α}

def Covers (js : List α) (f : Form α) := ∀ j, j ∉ js → f.coeff j = 0

def BoundedAt (H : Constraints α) (js : List α) :=
  ∀ x, Meets H x → ∀ j ∈ js, x j ∈ Icc (0:ℝ) 1

def shift {K : Type} [Add K] [Zero K] (i : α) (x : α → K) (s : K) (j : α) :=
  x j + if i = j then s else 0

def eliminate (i : α) (p f : Form α) : Form α :=
  f.minus (times (f.coeff i / p.coeff i) p)

def restore (i : α) (p : Form α) (y : α → ℚ) := shift i y (-p.run y / p.coeff i)

noncomputable def substitute (i : α) (p : Form α) (x : α → ℝ) :=
  shift i x (-p.ev x / (p.coeff i:ℝ))

def projected (i : α) (p : Form α) (H : Constraints α) := H.map (eliminate i p)

theorem ev_shift (f : Form α) (i : α) (x : α → ℝ) (s : ℝ) :
    f.ev (shift i x s) = f.ev x + (f.coeff i:ℝ)*s := by
  simp [ev,shift,mul_add,Finset.sum_add_distrib,mul_ite,add_assoc]

theorem ev_eliminate (i : α) (p f : Form α) (x : α → ℝ) :
    (eliminate i p f).ev x = f.ev (substitute i p x) := by
  rw [eliminate,ev_minus,ev_times,Rat.cast_div,substitute,ev_shift]
  ring

theorem restore_eq (i : α) (p : Form α) (y : α → ℚ) :
    (fun j => (restore i p y j:ℝ)) = substitute i p (fun j => (y j:ℝ)) := by
  ext j
  by_cases h : i = j <;> simp [restore,substitute,shift,h]

theorem projected_iff :
    Meets (projected i p H) x ↔ Meets H (substitute i p x) := by
  simp [Meets,projected,ev_eliminate]

theorem fixes (h : p.ev x = 0) (i : α) : substitute i p x = x := by
  ext j
  simp [substitute,h,shift]

omit [Fintype α] [DecidableEq α] in
theorem remove (hf : Covers (i::js) f) (hp : Covers (i::js) p) (hn : p.coeff i ≠ 0) :
    Covers js (eliminate i p f) := by
  intro j hj
  by_cases h : j = i
  · subst j
    simp [eliminate,minus,times,hn]
  have he : j ∉ i :: js := by simp [h,hj]
  simp [eliminate,minus,times,hp j he,hf j he]

theorem stays_bounded (h : BoundedAt H (i::js)) (hn : i ∉ js) (p : Form α) :
    BoundedAt (projected i p H) js := by
  intro x hx j hj
  have he := h _ (projected_iff.mp hx) j (List.mem_cons_of_mem _ hj)
  have hi : i ≠ j := fun e => hn (e.symm ▸ hj)
  simpa [substitute,shift,hi] using he

omit [DecidableEq α] in
theorem empty_ev (hc : Covers [] c) (x : α → ℝ) : c.ev x = (c.offset:ℝ) := by
  simp [ev,fun i => hc i (by simp)]

end RegularCapacity.Polytope
end

/-!
# A feasible point can be moved to an active row without increasing the objective
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Polytope

open MeasureTheory Filter Topology Set
open Form
variable {α : Type} [Fintype α] [DecidableEq α]
  {H : Constraints α} {i : α} {f p c : Form α} {x : α → ℝ} {js : List α}

theorem can_move (hb : BoundedAt H (i::js)) (hx : Meets H x)
    {d : ℝ} (hd : d = 1 ∨ d = -1) :
    ∃ f ∈ H, (f.coeff i:ℝ)*d < 0 := by
  by_contra! hn
  have h : Meets H (shift i x (2*d)) := by
    intro f hf
    rw [ev_shift]
    linarith only [hx f hf,hn f hf]
  have hp := hb x hx i (by simp)
  have hq := hb _ h i (by simp)
  simp only [shift,ite_true] at hq
  rcases hd with rfl|rfl
  · linarith only [hp.1,hq.2]
  linarith only [hp.2,hq.1]

theorem boundary (hb : BoundedAt H (i::js)) (hx : Meets H x) (c : Form α) :
    ∃ p ∈ H, p.coeff i ≠ 0 ∧ ∃ y, Meets H y ∧ p.ev y = 0 ∧ c.ev y ≤ c.ev x := by
  classical
  let d : ℝ := if c.coeff i ≤ 0 then 1 else -1
  have hd : d = 1 ∨ d = -1 := by unfold d;split <;> simp
  have hc : (c.coeff i:ℝ)*d ≤ 0 := by
    unfold d
    split
    · rw [mul_one];norm_cast
    rw [mul_neg_one,neg_nonpos]
    exact_mod_cast le_of_not_ge (by assumption)
  let B := H.toFinset.filter (fun f => (f.coeff i:ℝ)*d < 0)
  have hB (f : Form α) : f ∈ B ↔ f ∈ H ∧ (f.coeff i:ℝ)*d < 0 := by simp [B]
  have hne : B.Nonempty := by
    obtain ⟨f,hf,h⟩ := can_move hb hx hd
    exact ⟨f,(hB f).mpr ⟨hf,h⟩⟩
  let r := fun f : Form α => f.ev x / -((f.coeff i:ℝ)*d)
  obtain ⟨p,hp,hr⟩ := B.exists_min_image r hne
  obtain ⟨hp',hn⟩ := (hB p).mp hp
  have hn' : p.coeff i ≠ 0 := by intro e;simp [e] at hn
  have ha : 0 < -((p.coeff i:ℝ)*d) := neg_pos.mpr hn
  have he : 0 ≤ r p := div_nonneg (hx p hp') ha.le
  refine ⟨p,hp',hn',shift i x (d*r p),?_,?_,?_⟩
  · intro f hf
    rw [ev_shift,← mul_assoc]
    rcases lt_or_ge ((f.coeff i:ℝ)*d) 0 with h|h
    · have h' := (le_div_iff₀ (neg_pos.mpr h)).mp (hr f ((hB f).mpr ⟨hf,h⟩))
      linarith only [h']
    exact add_nonneg (hx _ hf) (mul_nonneg h he)
  · rw [ev_shift]
    have hh : r p * -((p.coeff i:ℝ)*d) = p.ev x := div_mul_cancel₀ _ ha.ne'
    linarith only [hh]
  rw [ev_shift,← mul_assoc]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg hc he)

end RegularCapacity.Polytope
end
