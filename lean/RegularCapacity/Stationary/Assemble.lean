import RegularCapacity.Stationary.Tail
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Joining the stationary profiles

The bounds in the lower-bound appendix apply on the entire half-line
starting at 11/40. The cut at a knot takes the left polynomial's curvature.
The height, first derivative and volatility agree from both sides.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Stationary

open Filter

def splice (r : ℝ) (f g : ℝ → ℝ) (x : ℝ) := if x ≤ r then f x else g x

theorem splice_cont {f g : ℝ → ℝ} {r : ℝ} (hf : Continuous f) (hg : Continuous g)
    (matchVal : f r = g r) : Continuous (splice r f g) :=
  Continuous.if_le hf hg continuous_id continuous_const fun x e => by
    change x = r at e
    exact e.symm ▸ matchVal

theorem splice_deriv {f g f' g' : ℝ → ℝ} {r : ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hg : ∀ x, HasDerivAt g (g' x) x)
    (mv : f r = g r) (ms : f' r = g' r) (x : ℝ) :
    HasDerivAt (splice r f g) (splice r f' g' x) x := by
  rcases lt_trichotomy x r with h|h|h
  · rw [show splice r f' g' x = f' x from ite_eq_left h.le]
    apply (hf x).congr_of_eventuallyEq
    exact (gt_mem_nhds h).mono fun y hy => ite_eq_left hy.le
  · subst x
    rw [show splice r f' g' r = f' r from ite_eq_left le_rfl]
    have hl : HasDerivWithinAt (splice r f g) (f' r) (Set.Iic r) r := by
      apply (hf r).hasDerivWithinAt.congr
      · exact fun _ ht => ite_eq_left ht
      · exact ite_eq_left le_rfl
    have hr : HasDerivWithinAt (splice r f g) (f' r) (Set.Ici r) r := by
      rw [ms]
      apply (hg r).hasDerivWithinAt.congr
      · intro z hz
        rcases (show r ≤ z from hz).eq_or_lt with eq|lt
        · subst z
          simp [splice,mv]
        · exact ite_eq_right lt.not_ge
      · simp [splice,mv]
    have hu := hl.union hr
    rw [Set.Iic_union_Ici] at hu
    exact hasDerivWithinAt_univ.mp hu
  · rw [show splice r f' g' x = g' x from ite_eq_right h.not_ge]
    apply (hg x).congr_of_eventuallyEq
    exact (lt_mem_nhds h).mono fun y hy => ite_eq_right hy.not_ge

def assemble (f : Cell → ℝ → ℝ) (g : ℝ → ℝ) : List Cell → ℝ → ℝ
  | [] => g
  | c :: cs => splice c.right (f c) (assemble f g cs)

def start : List Cell → ℝ
  | [] => boundary
  | c :: _ => c.left

abbrev heights := assemble Cell.H tail
abbrev slopes := assemble Cell.H₁ slope
abbrev curvatures := assemble Cell.H₂ curvature
abbrev volatilities := assemble Cell.σ (fun _ => 1)

theorem assemble_at_start (f : Cell → ℝ → ℝ) (g : ℝ → ℝ) (c : Cell)
    (cs : List Cell) :
    assemble f g (c :: cs) c.left = f c c.left := by
  rw [assemble]
  exact ite_eq_left (by linarith [c.width])

/-- The induction invariant for a suffix of the data list. -/
structure SuffixData (l : List Cell) : Prop where
  entries : ∀ c ∈ l, c ∈ cells
  adjacent : ∀ a b, (a,b) ∈ l.zip l.tail → (a,b) ∈ cells.zip cells.tail
  finalCell : ∀ c, l.getLast? = some c → c = lastCell

theorem full_data : SuffixData cells := by
  refine ⟨fun _ h => h,fun _ _ h => h,?_⟩
  intro c hc
  rw [List.getLast?_eq_getElem?, cells_length, List.getElem?_eq_getElem (by rw [cells_length]; decide)] at hc
  exact (Option.some.inj hc).symm

theorem suffix {c : Cell} {cs : List Cell} (h : SuffixData (c :: cs)) :
    SuffixData cs := by
  refine ⟨fun d hd => h.entries d (List.mem_cons_of_mem _ hd),?_,?_⟩
  · intro a b hp
    cases cs with
    | nil => simp at hp
    | cons d ds =>
      apply h.adjacent
      rw [List.tail_cons, List.zip_cons_cons]
      exact List.mem_cons_of_mem _ hp
  · intro d hd
    cases cs with
    | nil => simp at hd
    | cons e es => exact h.finalCell d (List.getLast?_cons_cons.trans hd)

theorem splice_data {c : Cell} {cs : List Cell} (h : SuffixData (c :: cs)) :
    c.right = start cs ∧ c.H c.right = heights cs c.right ∧
    c.H₁ c.right = slopes cs c.right ∧ c.σ c.right = volatilities cs c.right := by
  cases cs with
  | nil =>
    have he := h.finalCell c (by simp)
    subst c
    obtain ⟨hv,hd,hs⟩ := tail_joins
    rw [Cell.deriv_H, deriv_tail] at hd
    exact ⟨rfl, hv.symm, hd.symm, hs⟩
  | cons d ds =>
    have hp := h.adjacent c d (by simp)
    obtain ⟨hk,hv,hd,hs⟩ := Cell.join_at_knot hp
    rw [Cell.deriv_H, Cell.deriv_H] at hd
    refine ⟨hk,?_,?_,?_⟩
    · exact hv.trans (by rw [hk]; exact (assemble_at_start _ _ d ds).symm)
    · exact hd.trans (by rw [hk]; exact (assemble_at_start _ _ d ds).symm)
    · exact hs.trans (by rw [hk]; exact (assemble_at_start _ _ d ds).symm)

theorem regularity {l : List Cell} (h : SuffixData l) :
    (∀ x, HasDerivAt (heights l) (slopes l x) x) ∧
    Continuous (slopes l) ∧ Continuous (volatilities l) := by
  induction l with
  | nil =>
    exact ⟨tail_deriv, continuous_iff_continuousAt.mpr fun x => (slope_deriv x).continuousAt,
      continuous_const⟩
  | cons c cs ih =>
    obtain ⟨_,hv,hd,hs⟩ := splice_data h
    obtain ⟨ht,hc,hw⟩ := ih (suffix h)
    refine ⟨splice_deriv c.hasDeriv_H ht hv hd,
      splice_cont (continuous_iff_continuousAt.mpr
        fun x => (c.hasDeriv_H₁ x).continuousAt) hc hd, splice_cont ?_ hw hs⟩
    unfold Cell.σ Cell.localTime
    fun_prop

theorem curvature_off_knots (l : List Cell) (x : ℝ) (hx : x ∉ l.map Cell.right) :
    HasDerivAt (slopes l) (curvatures l x) x := by
  induction l with
  | nil => exact slope_deriv x
  | cons c cs ih =>
    rw [List.map_cons, List.mem_cons, not_or] at hx
    change HasDerivAt (splice c.right c.H₁ (slopes cs))
      (splice c.right c.H₂ (curvatures cs) x) x
    rcases lt_or_gt_of_ne hx.1 with h|h
    · rw [show splice c.right c.H₂ (curvatures cs) x = c.H₂ x from ite_eq_left h.le]
      apply (c.hasDeriv_H₁ x).congr_of_eventuallyEq
      exact (gt_mem_nhds h).mono fun y hy => ite_eq_left hy.le
    · rw [show splice c.right c.H₂ (curvatures cs) x = curvatures cs x
          from ite_eq_right h.not_ge]
      apply (ih hx.2).congr_of_eventuallyEq
      exact (lt_mem_nhds h).mono fun y hy => ite_eq_right hy.not_ge

structure Bounds (y v d k s : ℝ) : Prop where
  pos : 0 < v
  vol : s ∈ Set.Icc (0 : ℝ) 1
  obstacle : (1-s)^2 ≤ v
  drift : v + y*d/2 ≤ 0
  generator : v + y*d/2 + s^2*k/2 ≤ 0

theorem controls {l : List Cell} (h : SuffixData l) {y : ℝ} (hy : start l ≤ y) :
    Bounds y (heights l y) (slopes l y) (curvatures l y) (volatilities l y) := by
  induction l with
  | nil =>
    change boundary ≤ y at hy
    change Bounds y (tail y) (slope y) (curvature y) 1
    obtain ⟨hp,_,hg⟩ := tail_bounds hy
    rw [deriv_tail,deriv_slope] at hg
    refine ⟨hp, ⟨zero_le_one, le_rfl⟩, by simpa using hp.le, ?_, by simpa using hg⟩
    rw [show tail y + y*slope y/2 = tail y * (2-y^2/2) by unfold tail slope; ring]
    exact mul_nonpos_of_nonneg_of_nonpos hp.le (by nlinarith [boundary_gt])
  | cons c cs ih =>
    by_cases hcut : y ≤ c.right
    · have hb := c.stationary (h.entries c (by simp)) y ⟨hy,hcut⟩
      rw [Cell.deriv_H,Cell.deriv_H₁] at hb
      obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hb
      simp only [heights,slopes,curvatures,volatilities,assemble,splice,ite_eq_left hcut]
      exact ⟨h₁,h₂,h₃,h₄,h₅⟩
    · have hl : start cs ≤ y := by rw [← (splice_data h).1]; exact le_of_not_ge hcut
      simp only [heights,slopes,curvatures,volatilities,assemble,splice,ite_eq_right hcut]
      exact ih (suffix h) hl

/-- The differential inequality also holds at every reduced volatility. -/
theorem Bounds.reduced {y v d k s u : ℝ} (hb : Bounds y v d k s)
    (hu : 0 ≤ u) (hus : u ≤ s) : v + y*d/2 + u^2*k/2 ≤ 0 := by
  rcases le_total k 0 with hk|hk
  · linarith [hb.drift, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg u) hk]
  · have he : u^2 ≤ s^2 := by nlinarith
    linarith [hb.generator, mul_le_mul_of_nonneg_right he hk]

theorem on_tail {l : List Cell} (h : SuffixData l) {y : ℝ} (hy : boundary ≤ y) :
    start l ≤ boundary ∧ heights l y = tail y ∧ volatilities l y = 1 := by
  induction l with
  | nil => exact ⟨le_rfl,rfl,rfl⟩
  | cons c cs ih =>
    obtain ⟨hs,he,hv⟩ := ih (suffix h)
    obtain ⟨hk,hj,_,hw⟩ := splice_data h
    refine ⟨?_,?_⟩
    · change c.left ≤ boundary
      linarith [c.width]
    rcases (hk.le.trans (hs.trans hy)).eq_or_lt with eq|lt
    · subst y
      simp only [heights,volatilities,assemble,splice,le_refl,ite_true]
      exact ⟨hj.trans he,hw.trans hv⟩
    · simp only [heights,volatilities,assemble,splice,ite_eq_right lt.not_ge]
      exact ⟨he,hv⟩

theorem vol_zero {y : ℝ} (hy : y ≤ 3/10) : volatilities cells y = 0 := by
  have hcut : y ≤ firstCell.right := zero_region.2.1.symm ▸ hy
  change splice firstCell.right firstCell.σ (volatilities cells.tail) y = 0
  exact (ite_eq_left hcut).trans (zero_region.2.2 y)

theorem vol_one {y : ℝ} (hy : 181/40 ≤ y) : volatilities cells y = 1 :=
  (on_tail full_data (boundary_eq.symm ▸ hy)).2.2

theorem deriv_heights : deriv (heights cells) = slopes cells :=
  funext fun x => ((regularity full_data).1 x).deriv

theorem profile_C1 : ContDiff ℝ 1 (heights cells) := by
  rw [contDiff_one_iff_deriv,deriv_heights]
  exact ⟨fun x => ((regularity full_data).1 x).differentiableAt,(regularity full_data).2.1⟩

theorem volatility_continuous : Continuous (volatilities cells) :=
  (regularity full_data).2.2

/-- At a knot, the curvature in the bound is the one from the left cell. -/
theorem profile_bounds {y : ℝ} (hy : 11/40 ≤ y) :
    Bounds y (heights cells y) (deriv (heights cells) y) (curvatures cells y)
      (volatilities cells y) := by
  rw [deriv_heights]
  have h : start cells = 11/40 := zero_region.1
  exact controls full_data (h.le.trans hy)

/-- Away from the finite knot list the curvature is the actual second derivative. -/
theorem stationary_profile {y : ℝ} (hy : 11/40 ≤ y) (hk : y ∉ cells.map Cell.right) :
    Bounds y (heights cells y) (deriv (heights cells) y) (deriv (deriv (heights cells)) y)
      (volatilities cells y) := by
  have hd : deriv (deriv (heights cells)) y = curvatures cells y := by
    rw [deriv_heights]
    exact (curvature_off_knots cells y hk).deriv
  rw [hd]
  exact profile_bounds hy

end RegularCapacity.Stationary
end
