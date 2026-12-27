import RegularCapacity.Guard.Available

/-!
# Sampling and reconstruction with bounded matrix operands
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Guard

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Readout Empirical Replacement Variation
open scoped Real
variable {p q k i : ℕ} {s : Side} {P Q : Code k s} {a b δ ε : ℝ}
  {U V : Fin k → Input k → ℝ} {c : Vec k} {f g : Input k → ℝ}
  {x y : Family (width k s)}

theorem Available.action {x : Family (width k .col)}
    (hA : Limited a (initial a U V)) (hx : Available a U V (s := .col) x)
    (ha : 0 < a) (hf : Measurable f) (hi : MemLp f 2 (iid k)) (heq : x = read .col f) :
    Available a U V (s := .row) (applyMat (initial a U V) x) := by
  refine ⟨hA.bdd hx.bounded,fun ε he => ?_⟩
  obtain ⟨K,hK,h⟩ := hA
  subst x
  obtain ⟨P,hs,hc,hP⟩ := capped_read (ε := ε/(√K+1)) ha hf hi hx (by positivity)
  refine ⟨.mul P,.mul hs hc,?_⟩
  filter_upwards [h,hP] with w hw hp
  have hh := rms_act hw hK ((run a U V P - read .col f) w)
  simp only [Replacement.act,Pi.sub_apply] at hh
  erw [mulVec_sub] at hh
  exact hh.trans_lt (budget (Real.sqrt_nonneg K) he hp)

theorem Available.transpose {x : Family (width k .row)}
    (hA : Limited a (initial a U V)) (hx : Available a U V (s := .row) x)
    (ha : 0 < a) (hf : Measurable f) (hi : MemLp f 2 (iid k)) (heq : x = read .row f) :
    Available a U V (s := .col) (applyMat (adj (initial a U V)) x) := by
  refine ⟨hA.adj.bdd hx.bounded,fun ε he => ?_⟩
  obtain ⟨K,hK,h⟩ := hA.adj
  subst x
  obtain ⟨P,hs,hc,hP⟩ := capped_read (ε := ε/(√K+1)) ha hf hi hx (by positivity)
  refine ⟨.trans P,.trans hs hc,?_⟩
  filter_upwards [h,hP] with w hw hp
  have hh := rms_act hw hK ((run a U V P - read .row f) w)
  simp only [Replacement.act,Pi.sub_apply] at hh
  erw [mulVec_sub] at hh
  exact hh.trans_lt (budget (Real.sqrt_nonneg K) he hp)

theorem get_one (ha : 0 < a) (U V : Fin k → Input k → ℝ) (s : Side) :
    Available a U V (constant k s 1) := by
  have he := (second (k := k) (f := fun _ => 1) ha measurable_const (memLp_const _) s).bdd
  exact Available.exact (s := s) .one .one he

theorem get_const (ha : 0 < a) (U V : Fin k → Input k → ℝ) (s : Side) (t : ℝ) :
    Available a U V (constant k s t) := by
  have he := (get_one ha U V s).smul t
  rwa [show t • constant k s 1 = constant k s t by ext;simp [constant]] at he

theorem get_aux (ha : 0 < a) (U V : Fin k → Input k → ℝ) (s : Side) (j : Fin k) :
    Available a U V (aux s j) := by
  have hp : MeasurePreserving (fun x : Input k => x.2 j) (iid k) Smoothing.normal :=
    measurePreserving_snd.comp (tag_law j)
  have hi : MemLp (fun x : Input k => x.2 j) 2 (iid k) :=
    Smoothing.square.comp_measurePreserving hp
  have hb := (second ha hp.measurable hi s).bdd
  cases s <;> exact Available.exact (.aux j) (.aux j) hb

theorem sum {u : Fin k → Family (width k s)} (ha : 0 < a)
    (S : Finset (Fin k)) (h : ∀ j ∈ S, Available a U V (u j)) :
    Available a U V (∑ j ∈ S, u j) := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty];exact (get_one ha U V s).zero
  | @insert j S hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

theorem get_piece (ha : 0 < a)
    (h : ∀ j : Fin k, j.val < i → Available a U V (read s (shock j))) (hf : Piece f) :
    Available a U V (read s (f ∘ truncate k i)) := by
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
    (h : ∀ j : Fin k, j.val < i → Available a U V (read s (shock j)))
    (hf : Reads i f) (hi : MemLp f 2 (iid k)) :
    Available a U V (read s f) := by
  apply Available.limit (s := s) (x := read s f) (second ha hf.1 hi s).bdd
  intro ε he
  obtain ⟨g,hg,hj,hl⟩ := Readout.adapted hf hi
    (div_pos (pow_pos he 2) (weight_pos ha s))
  exact ⟨_,get_piece ha h hg,error ha hf.1 hi (hg.continuous.measurable.comp
    (truncate_meas _ _)) hj he hl⟩

end RegularCapacity.Guard
end

/-!
# Bounded matrix inputs retain the Gaussian initialization guarantee
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Guard

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Readout Empirical Replacement Variation
open scoped Real
variable {p q k i : ℕ} {s : Side} {P Q : Code k s} {a b δ ε : ℝ}
  {U V : Fin k → Input k → ℝ} {c : Vec k} {f g : Input k → ℝ}
  {x y : Family (width k s)}

structure RecoveredBoth (a : ℝ) (U V : Fin k → Input k → ℝ) (j : Fin k) : Prop where
  row : Available a U V (s := .row) (rowDir a U j)
  column : Available a U V (s := .col) (colDir V j)
  row_noise : Available a U V (s := .row) (R j)
  col_noise : Available a U V (s := .col) (Empirical.C j)

theorem remove {z : Family (width k s)} (hx : Available a U V x) (hy : Available a U V y)
    (he : Close a x (z+y)) : Available a U V z := by
  have hz := (hx.close he.symm).sub hy
  rwa [add_sub_cancel_right] at hz

theorem recover (ha : 0 < a) (hu : Rows a b δ c U) (hv : Cols δ c V) (j : Fin k) :
    RecoveredBoth a U V j := by
  induction j using Fin.strong_induction_on with
  | h j ih =>
    have hA : Limited a (initial a U V) := limited hu hv (Nat.zero_le _)
    have hr : Available a U V (s := .row) (rowDir a U j) :=
      (evaluate (s := .row) ha (fun l hl => (ih l hl).row_noise)
        (hu.reads j) (hu.square j)).smul (√a)⁻¹
    have hp : Available a U V (s := .col)
        (∑ l ∈ Finset.univ.filter (· < j), backCoeff a U l j • colDir V l) := by
      apply sum ha
      intro l hl
      exact (ih l (Finset.mem_filter.mp hl).2).column.smul _
    have hc : Available a U V (s := .col) (Empirical.C j) :=
      remove (hr.transpose (f := fun z => (√a)⁻¹ * U j z) hA ha
        (measurable_const.mul (hu.measurable j)) ((hu.square j).const_mul _) rfl) hp (backward ha hu hv j)
    have haux (l : Fin k) (hl : l.val < j.val+1) :
        Available a U V (s := .col) (read .col (shock l)) := by
      rcases (show l ≤ j from Nat.le_of_lt_succ hl).eq_or_lt with rfl|he
      · exact hc
      exact (ih l he).col_noise
    have hcol : Available a U V (s := .col) (colDir V j) :=
      evaluate ha haux (hv.reads j).reads (hv.square j)
    exact ⟨hr,hcol,remove (hcol.action hA ha (hv.measurable j) (hv.square j) rfl) (hr.smul _) (forward ha hu hv j),hc⟩

theorem initialized (ha : 0 < a) (hu : Rows a b δ c U) (hv : Cols δ c V) :
    Available a U V (s := .col) (ideal δ V) := by
  unfold ideal
  apply sum ha
  intro j _
  exact (recover ha hu hv j).column.smul _

theorem unit_error (P : Code k .col) (z : Raw k p q) (y : Vec q)
    (hy : ∀ j, y j = 1 ∨ y j = -1) :
    rms q ((show Vec q from output (clip 1 P) z)-y) ≤
      rms q ((show Vec q from output P z)-y) := by
  apply rms_mono
  intro j
  have he : bound 1 (y j) = y j := by
    apply bound_eq
    rcases hy j with h|h <;> rw [h] <;> norm_num
  have ht := bound_lip 1 (Readout.eval z.1 (scaled q z.2) P j) (y j)
  rw [he] at ht
  erw [← eval_clip 1 z.1 (scaled q z.2) P j] at ht
  exact ht

theorem clip_good {P : Code k .col} {z : Raw k p q} {y : Vec q} {K : ℝ}
    (hK : 0 ≤ K) (hA : Bound (scaled q z.2) K)
    (hy : ∀ j, y j = 1 ∨ y j = -1)
    (hd : rms q (Empirical.deficit b (scaled q z.2 *ᵥ y)) < ε/2)
    (he : 0 < ε) (hx : rms q ((show Vec q from output P z) - y) < min ε ((ε/2)/(√K+1))) :
    good b ε (clip 1 P) z :=
  good_of_close (P := clip 1 P) hK hA hy hd he ((unit_error P z y hy).trans_lt hx)

theorem program (ha : 0 < a) (h : a < Canonical.value) :
    ∃ b > 0, ∀ ε > 0, ∃ k : ℕ, ∃ P : Code k .col,
      Safe k P ∧ Capped P ∧ ∀ᶠ w in typical k a, good b ε P w.2 := by
  obtain ⟨b,hb,h₀⟩ := ideal_shortfall ha h
  refine ⟨b,hb,fun ε he => ?_⟩
  obtain ⟨δ,k,c,U,V,_,hu,hv,hi⟩ := h₀ _ (half_pos he)
  obtain ⟨P,hs,hP⟩ := (initialized ha hu hv).approx
    (min ε ((ε/2)/(√(level a)+1))) (by positivity)
  refine ⟨k,clip 1 P,hs.clip 1,capped_clip 1 P,?_⟩
  apply transfer hu hv (P := fun _ _ => good b ε (clip 1 P)) (good_meas (clip 1 P) b ε)
  filter_upwards [hi,hP,operator hu hv (Nat.zero_le k)] with w hw hp hw'
  exact clip_good (P := P) (z := reveal a U V w) (y := ideal δ V w) (ε := ε)
    (level_nonneg a) hw' hw.1 hw.2 he hp

end RegularCapacity.Guard
end

/-!
# Simultaneous quadratic expansions through a fixed vector circuit
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Guard

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Readout Empirical Replacement Variation
open scoped Real
variable {p q k i : ℕ} {s : Side} {P Q : Code k s} {a b δ ε : ℝ}
  {U V : Fin k → Input k → ℝ} {c : Vec k} {f g : Input k → ℝ}
  {x y : Family (width k s)}
variable {K N M h B : ℝ} {ϕ : ℝ → ℝ}

theorem transpose_change (A : Mat p q) (h : ℝ) (e : Slot p q) (t : ℝ) :
    (change A h e t)ᵀ = Aᵀ + Matrix.single e.2 e.1 (h*t) := by
  unfold change
  erw [Matrix.transpose_add,Matrix.transpose_single]

def Stable (P : Code k s) (ϕ : ℝ → ℝ) (K B : ℝ) : Prop :=
  ∀ {p q : ℕ} {N h : ℝ} (e : Tape k p q) (A : Mat p q), Bound A K →
    (p:ℝ) ≤ N → (q:ℝ) ≤ N → |h| ≤ 1 →
    Jet N h B (compute ϕ e A P) (fun i t => compute ϕ e (change A h i t) P)

theorem Safe.stable (hp : Safe k P) (hk : 0 ≤ K) (hc : Near ϕ) (hg : Smooth ϕ M) :
    ∃ B : ℝ, 0 ≤ B ∧ Stable P ϕ K B := by
  induction hp with
  | one =>
    refine ⟨0,le_rfl,fun e A _ h₁ _ _ => ?_⟩
    simp only [compute]
    exact Jet.const ((Nat.cast_nonneg _).trans h₁) _
  | aux j =>
    refine ⟨0,le_rfl,fun e A _ h₁ _ _ => ?_⟩
    simp only [compute]
    exact Jet.const ((Nat.cast_nonneg _).trans h₁) _
  | add _ _ hf hj =>
    obtain ⟨B,hb,hf⟩ := hf
    obtain ⟨C,hs,hj⟩ := hj
    exact ⟨2*B+2*C,by positivity,fun e A ha h₁ h₂ hh =>
      (hf e A ha h₁ h₂ hh).add (hj e A ha h₁ h₂ hh)⟩
  | scale r _ hf =>
    obtain ⟨B,hb,hf⟩ := hf
    exact ⟨(r:ℝ)^2*B,by positivity,fun e A ha h₁ h₂ hh => (hf e A ha h₁ h₂ hh).smul _⟩
  | pos _ hf =>
    obtain ⟨B,hb,hf⟩ := hf
    exact ⟨Variation.mapBudget M B,by have := hg.nonneg; unfold Variation.mapBudget sqBudget; positivity,
      fun e A ha h₁ h₂ hh => (hf e A ha h₁ h₂ hh).map hh hg⟩
  | mul _ hx hf =>
    obtain ⟨B,hb,hf⟩ := hf
    obtain ⟨R,hr,hx⟩ := hx
    refine ⟨matBudget K (R^2) B,by unfold matBudget; positivity,fun e A ha h₁ h₂ hh => ?_⟩
    exact (hf e A ha h₁ h₂ hh).action hk ha hh (sq_nonneg _)
      (fun i => sq_le_sq.mpr ((hx _ _ e A ϕ hc i).trans (le_abs_self _)))
      Prod.fst Prod.snd (row_slots h₂)
  | trans _ hx hf =>
    obtain ⟨B,hb,hf⟩ := hf
    obtain ⟨R,hr,hx⟩ := hx
    refine ⟨matBudget K (R^2) B,by unfold matBudget; positivity,fun e A ha h₁ h₂ hh => ?_⟩
    simp only [compute,dim,transpose_change]
    exact (hf e A ha h₁ h₂ hh).action hk (ha.transpose hk) hh (sq_nonneg _)
      (fun i => sq_le_sq.mpr ((hx _ _ e A ϕ hc i).trans (le_abs_self _)))
      Prod.snd Prod.fst (col_slots h₁)

end RegularCapacity.Guard
end
