import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One-step delay in the alternating construction

Index i labels the interval from grid point i to grid point i + 1.
Thus w i and coeff p w i are the paper's w and b at index i + 1,
whereas p i and spent p w i are measured at grid point i.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Initialization

def total (w : ℕ → ℝ) (n : ℕ) := ∑ i ∈ Finset.range n, w i

theorem total_succ (w : ℕ → ℝ) (n : ℕ) : total w (n+1) = total w n + w n :=
  Finset.sum_range_succ w n

def spent (p w : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => min (spent p w i + w i) (p i)

def residual (p w : ℕ → ℝ) (i : ℕ) := p i - spent p w i

def coeff (p w : ℕ → ℝ) (i : ℕ) := Real.sqrt (min (w i) (residual p w i))

variable {p w : ℕ → ℝ} {n : ℕ} {δ : ℝ}

/-- The unrolled terms are the initial deficit and one deficit for each deadline. -/
def terms (p w : ℕ → ℝ) (n : ℕ) (q : ℝ) : Set ℝ :=
  {x | x = q - total w n ∨ ∃ i < n, x = q - p i - (total w n - total w (i+1))}

theorem deficit_le_iff (p w : ℕ → ℝ) (n : ℕ) (q d : ℝ) :
    q - spent p w n ≤ d ↔ q - total w n ≤ d ∧
    ∀ i < n, q - p i - (total w n - total w (i+1)) ≤ d := by
  induction n generalizing q with
  | zero => simp [spent,total]
  | succ n ih =>
    have hs : q - spent p w (n+1) ≤ d ↔
        (q-w n) - spent p w n ≤ d ∧ q-p n ≤ d := by
      rw [spent, sub_le_comm, le_min_iff]
      constructor
      · rintro ⟨h,h'⟩
        exact ⟨by linarith,by linarith⟩
      · rintro ⟨h,h'⟩
        exact ⟨by linarith,by linarith⟩
    rw [hs,ih,Nat.forall_lt_succ_right,total_succ]
    constructor
    · rintro ⟨⟨ha,hb⟩,hc⟩
      exact ⟨by linarith, fun i hi => by linarith [hb i hi], by linarith⟩
    · rintro ⟨ha,hb,hc⟩
      exact ⟨⟨by linarith,fun i hi => by linarith [hb i hi]⟩,by linarith⟩

theorem deficit_mem (p w : ℕ → ℝ) (n : ℕ) (q : ℝ) :
    q - spent p w n ∈ terms p w n q := by
  induction n generalizing q with
  | zero => left; simp [spent,total]
  | succ n ih =>
    rw [spent,min_def]
    split
    · rcases ih (q-w n) with ha|⟨i,hi,he⟩
      · left; rw [total_succ]; linarith
      · right; refine ⟨i,Nat.lt_succ_of_lt hi,?_⟩; rw [total_succ]; linarith
    · right; exact ⟨n,Nat.lt_succ_self n,by ring⟩

theorem lag_max (p w : ℕ → ℝ) (n : ℕ) :
    IsGreatest (terms p w n (p n)) (residual p w n) := by
  refine ⟨deficit_mem p w n (p n),?_⟩
  obtain ⟨ha,hb⟩ := (deficit_le_iff p w n (p n) (residual p w n)).mp le_rfl
  rintro x (rfl|⟨i,hi,rfl⟩)
  · exact ha
  · exact hb i hi

/-- Only the discrete moment inequalities and grid weights enter this bound. -/
structure Budget (p w : ℕ → ℝ) (n : ℕ) (δ : ℝ) : Prop where
  mesh : 0 ≤ δ
  initial : 0 ≤ p 0
  step : ∀ i < n, p i ≤ p (i+1)
  weights : ∀ i < n, w i ∈ Set.Icc (0 : ℝ) δ
  terminal : p n ≤ total w n
  tails : ∀ i < n, p n - p i ≤ total w n - total w i

namespace Budget

theorem remaining (h : Budget p w n δ) {i : ℕ} (hi : i ≤ n) :
    0 ≤ residual p w i := by
  cases i with
  | zero => simpa [residual,spent] using h.initial
  | succ i =>
    apply sub_nonneg.mpr
    rw [spent]
    exact (min_le_right _ _).trans (h.step i hi)

theorem coeff_sq (h : Budget p w n δ) {i : ℕ} (hi : i < n) :
    coeff p w i ^ 2 = min (w i) (residual p w i) :=
  Real.sq_sqrt (le_min (h.weights i hi).1 (h.remaining hi.le))

theorem update (h : Budget p w n δ) {i : ℕ} (hi : i < n) :
    spent p w (i+1) = spent p w i + coeff p w i ^ 2 := by
  rw [spent, h.coeff_sq hi, residual, min_def, min_def]
  split <;> split <;> linarith

theorem sum_sq (h : Budget p w n δ) {k : ℕ} (hk : k ≤ n) :
    (∑ i ∈ Finset.range k, coeff p w i ^ 2) = spent p w k := by
  induction k with
  | zero => simp [spent]
  | succ k ih => rw [Finset.sum_range_succ,ih (Nat.le_of_succ_le hk),h.update hk]

theorem lag (h : Budget p w n δ) : residual p w n ≤ δ := by
  apply (deficit_le_iff p w n (p n) δ).mpr
  refine ⟨by linarith [h.mesh,h.terminal],?_⟩
  intro i hi
  rw [total_succ]
  linarith [h.tails i hi,(h.weights i hi).2]

end Budget
end RegularCapacity.Initialization
end
