import RegularCapacity.Spectral.Gap
import RegularCapacity.Spectral.TracePath
import RegularCapacity.Spectral.Input

/-!
# Fixed diagonals, from the gap and deleted forms to the spectral estimates

All tolerances here precede the choice of dimensions and weights.
The gap event is needed for the full matrix and its row deletions.
Column deletion follows from restriction to a principal subspace.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Spectral

open Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable [DecidableEq ι] [DecidableEq κ]

variable {A : Matrix ι κ ℝ} {B : κ → ℝ} {r : ι → ℝ} {n η M c K t : ℝ}

omit [DecidableEq ι] [DecidableEq κ] in
theorem Admissible.tilt (h : Admissible n η B r) (hn : 0 < n)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : Admissible n η B (Spectral.tilt r t) := by
  have hu : ∀ i, t*r i ≤ r i := fun i => mul_le_of_le_one_left (h.rows i).1 ht.2
  have hl : ∀ i, 0 ≤ t*r i := fun i => mul_nonneg ht.1 (h.rows i).1
  refine ⟨h.low,h.high,h.mean,fun i => ⟨hl i,(hu i).trans (h.rows i).2⟩,?_⟩
  exact (mul_le_mul_of_nonneg_left
    (avg_mono hn.le fun i => pow_le_pow_left₀ (hl i) (hu i) 2)
    (avg_nonneg hn.le fun _ => sq_nonneg _)).trans h.stable

def invBudget (η c : ℝ) := 1/(lowerGap η c)^2

def rowBudget (η M K : ℝ) :=
  2*(1/η^2) + 2*((1/η^2*M*K)*(M*(1/η^2)))

def fixedBudget (η c M : ℝ) := max (invBudget η c) (rowBudget η M (invBudget η c))

theorem fixedBudget_nonneg (η c M : ℝ) : 0 ≤ fixedBudget η c M :=
  le_trans (show 0 ≤ invBudget η c by unfold invBudget; positivity) (le_max_left _ _)

omit [DecidableEq κ] in
theorem bound_rowResolvent (had : Admissible n η B r) (hp : 0 < η)
    (hm : 0 ≤ M) (ha : Bound A M) {L : Matrix κ κ ℝ} (hl : Bound L K) (hk : 0 ≤ K) :
    Bound (rowResolvent A (penalty ∘ r) L) (rowBudget η M K) := by
  have hd := had.penalty_bound hp
  exact hd.sub (((hd.mul ha (by positivity)).mul hl (by positivity)).mul
    ((ha.transpose hm).mul hd hm) (by positivity))

structure Gaps (A : Matrix ι κ ℝ) (n c : ℝ) (B : κ → ℝ) (r : ι → ℝ) : Prop where
  full : Gap (whiten A n B r) c
  rows : ∀ i, Gap (whiten (keep i*A) n B r) c

theorem Gaps.bounds (hg : Gaps A n c B r) (had : Admissible n η B r)
    (hp : 0 < η) (hc : 0 < c) (hm : 0 ≤ M) (ha : Bound A M) :
    InverseBounds A n (fixedBudget η c M) B r := by
  have hl := hg.full.coeff had hp hc
  have hrow := fun i => (hg.rows i).coeff had hp hc
  have hmin := fun j => hl.padded (min_le_left _ _) j
  have hpos := lowerGap_pos hp hc
  have hcol : Bound (invCol A n B r) (invBudget η c) := hl.inv_bound hpos
  have hbud : 0 ≤ invBudget η c := by unfold invBudget; positivity
  refine ⟨hl.inverse hpos,fun i => (hrow i).inverse hpos,
    fun j => principal_of_padded ((hmin j).inverse hpos),
    hcol.mono (le_max_left _ _),
    (bound_rowResolvent had hp hm ha hcol hbud).mono (le_max_right _ _),
    fun i => ((hrow i).inv_bound hpos).mono (le_max_left _ _),?_⟩
  intro j
  have hj : Bound (minorInv A n B r j) (invBudget η c) := by
    have h := (keep_bound j).mul ((hmin j).inv_bound hpos) zero_le_one
    simpa only [one_mul,mul_one,minorInv,invBudget] using h.mul (keep_bound j) (by positivity)
  exact (bound_rowResolvent had hp hm ha hj hbud).mono (le_max_right _ _)


/-- The proof works with the finite empirical row mean throughout.
Only the deleted-form error and the inverse bound depend on the gap;
no convergence of the empirical measures is required. -/
theorem fixed_traces (hp : η ∈ Set.Ioc (0 : ℝ) (1/2))
    {δ : ℝ} (hd : 0 < δ) :
    ∃ ε > 0, ∀ {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
      {A : Matrix ι κ ℝ} {n c M : ℝ} {B : κ → ℝ} {r : ι → ℝ},
      0 < n → (Fintype.card κ : ℝ) = n → Admissible n η B r →
      0 < c → 0 ≤ M → Bound A M → 2*√(fixedBudget η c M)/n ≤ ε →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, Gaps A n c B (tilt r t)) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, DeletedForms A n ε B (tilt r t)) →
      ∀ a ∈ Set.Ioc (0 : ℝ) c, ∀ s : Spectrum (whiten A n B r),
        TraceEstimates A n a δ 0 B r s := by
  obtain ⟨ε,he,h⟩ := fixed_trace_accuracy hp hd
  refine ⟨ε,he,?_⟩
  intro ι κ _ _ _ _ A n c M B r hn hn' had hc hm ha hsmall hg hf a ha' s
  have hi := fun t ht => (hg t ht).bounds (had.tilt hn ht) hp.1 hc hm ha
  obtain ⟨hl,hr⟩ := h hn hn' had (fixedBudget_nonneg _ _ _) hsmall hi hf
  have hend := (hg 1 ⟨zero_le_one,le_rfl⟩).full.mono ha'.2
  rw [show tilt r 1 = r from funext fun i => one_mul (r i)] at hend
  refine ⟨(hend.smallCount s).le,?_,?_⟩
  · rw [← hend.unclip s (had.column_pos hp.1) ha'.1]
    exact hl.le
  · rw [← hend.unclip s (had.column_pos hp.1) ha'.1]
    exact hr.le

end RegularCapacity.Spectral
end
