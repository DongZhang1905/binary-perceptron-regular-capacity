import RegularCapacity.Spectral.Truncation
import RegularCapacity.Spectral.Joint

/-!
# From the small-eigenvalue count and two traces to the joint inequality

The three estimates below are precisely the spectral inputs needed
for the last part of the joint bound. The choices of the noise
coefficients and the location in the matrix path are unrestricted
once these estimates hold. This implication is deterministic.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Spectral

open Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable [DecidableEq ι] [DecidableEq κ]

open Filter Topology

/-- The count is an integer bound; δ is an absolute trace tolerance
after normalization by n. -/
structure TraceEstimates (A : Matrix ι κ ℝ) (n c δ : ℝ) (k : ℕ) (B : κ → ℝ)
    (r : ι → ℝ) (s : Spectrum (whiten A n B r)) : Prop where
  few : s.smallCount c ≤ k
  columns : |(clippedL s c).trace / n - 1| ≤ δ
  rows : |(rowResolvent A (penalty ∘ r) (clippedL s c)).trace / n - avg n r| ≤ δ

def UniformTraces (A : Matrix ι κ ℝ) (n η c δ : ℝ) (k : ℕ) :=
  ∀ B r, Admissible n η B r → ∃ s, TraceEstimates A n c δ k B r s

def budget (η c M : ℝ) (k : ℕ) := max (raiseBudget η c M k) (mapBudget η c M)

theorem budget_nonneg {η c M : ℝ} (hp : 0 < η) (hc : 0 < c) (hm : 0 ≤ M) (k : ℕ) :
    0 ≤ budget η c M k := by unfold budget raiseBudget mapBudget; positivity

variable {A : Matrix ι κ ℝ} {n η c δ M : ℝ} {k : ℕ}

theorem UniformTraces.regularize (ht : UniformTraces A n η c δ k)
    (hn : 0 < n) (hp : 0 < η) (hc : 0 < c) (ha : Bound A M)
    (hm : (Fintype.card ι : ℝ)/n ≤ M) :
    UniformResolvents A n η (budget η c M k) δ := by
  intro B r had
  obtain ⟨s,hs⟩ := ht B r had
  have hcol := (abs_le.mp hs.columns).2
  have hrow := (abs_le.mp hs.rows).1
  have hpos : 0 ≤ M := le_trans (by positivity) hm
  refine ⟨correction s c,clippedL s c,?_,?_,?_,clipped_inverse s hc (had.column_pos hp),
    clipped_symm s c,?_,?_,?_⟩
  · exact sandwich_factor (invRoot_T B) (s.shift_factor c)
  · exact (correction_trace s hc had hn hp hm hs.few).trans (le_max_left _ _)
  · rw [correction_id s c (had.column_pos hp)]
    exact sandwich_factor (invRoot_T B) (s.raised_factor c hc)
  · rw [mul_comm,← div_le_iff₀ hn]; linarith
  · rw [mul_comm n,← le_div_iff₀ hn]; linarith
  · exact (clipped_map_bound s hc had hp ha hpos).mono (le_max_right _ _)


/-- For any family of data, take the fixed trace tolerances first.
This covers sequences of arbitrary choices on a common event. -/
theorem joint_of_traces {α : Type*} {l : Filter α} {I J H : α → Type*}
    [∀ a, Fintype (I a)] [∀ a, Fintype (J a)]
    [∀ a, DecidableEq (I a)] [∀ a, DecidableEq (J a)]
    [∀ a, NormedAddCommGroup (H a)] [∀ a, InnerProductSpace ℝ (H a)]
    {A : ∀ a, Matrix (I a) (J a) ℝ} {e : ∀ a, I a → J a → H a}
    {v : ∀ a, J a → H a} {x : ∀ a, J a → ℝ} {n p ρ : α → ℝ} {M : ℝ}
    (hn : Tendsto n l atTop) (ho : Tendsto (fun a => ρ a / n a) l (𝓝 0))
    (hb : ∀ᶠ a in l, PathBounds (n a) (p a) M (ρ a) (e a) (x a) (v a))
    {K : ℝ} (hk : 0 ≤ K)
    (ha : ∀ᶠ a in l, Bound (A a) K ∧ (Fintype.card (I a) : ℝ)/n a ≤ K)
    (hr : ∀ η ∈ Set.Ioc (0 : ℝ) (1/2), ∀ δ > 0, ∃ c > 0, ∃ k,
      ∀ᶠ a in l, UniformTraces (A a) (n a) η c δ k) :
    Tendsto (fun a => jointGap (n a) (p a) (A a) (e a) (x a) (v a)) l (𝓝 0) := by
  apply joint_of_uniform hn ho hb
  intro η hη δ hd
  obtain ⟨c,hc,k,ht⟩ := hr η hη δ hd
  refine ⟨budget η c K k,budget_nonneg hη.1 hc hk k,?_⟩
  apply ((hb.and ha).and ht).mono
  rintro a ⟨⟨hpath,hop,hm⟩,htrace⟩
  exact htrace.regularize hpath.pos hη.1 hc hop hm

end RegularCapacity.Spectral
end
