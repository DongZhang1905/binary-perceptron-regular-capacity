import RegularCapacity.Spectral.Equations
import Mathlib.Topology.Instances.Matrix

/-!
# The trace path at fixed diagonals

Continuity is derived from invertibility on the entire interval. Only
the full coefficient is inverted in this step. The initial values are
computed exactly from the empirical weights.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Spectral

open Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable [DecidableEq ι] [DecidableEq κ]

variable {A : Matrix ι κ ℝ} {n K η ε : ℝ} {B : κ → ℝ} {r : ι → ℝ}

theorem trace_continuous (hp : 0 < η) (had : Admissible n η B r)
    (hi : ∀ t ∈ Set.Icc (0 : ℝ) 1, InverseBounds A n K B (tilt r t)) :
    ContinuousOn (fun t => (invCol A n B (tilt r t)).trace / n) (Set.Icc 0 1) ∧
    ContinuousOn (fun t => (invRow A n B (tilt r t)).trace / n) (Set.Icc 0 1) := by
  let I := Set.Icc (0 : ℝ) 1
  have hd : Continuous (fun t : I => diagonal (penalty ∘ tilt r t)) := by
    apply Continuous.matrix_diagonal
    apply continuous_pi
    intro i
    change Continuous (fun t : I => (t.val*r i)/(1-t.val*r i))
    exact (continuous_subtype_val.mul continuous_const).div
      (continuous_const.sub (continuous_subtype_val.mul continuous_const))
      fun t => sub_ne_zero.mpr (had.tilt_le hp t.property i).ne'
  have hc : Continuous (fun t : I => diagonal (diagonalCost n B (tilt r t))) := by
    apply Continuous.matrix_diagonal
    apply continuous_pi
    intro j
    simp only [diagonalCost,show ∀ t, avg n (tilt r t) = t * avg n r from
      fun t => avg_mul n t r]
    exact continuous_const.sub (continuous_subtype_val.mul continuous_const)
  have hm : Continuous (fun t : I => linCoeff A n B (tilt r t)) :=
    hc.add ((continuous_const.matrix_mul hd).matrix_mul continuous_const)
  have hl : Continuous (fun t : I => invCol A n B (tilt r t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have ht := Matrix.det_ne_zero_of_right_inverse (hi t t.property).full
    have h' := continuousAt_matrix_inv (linCoeff A n B (tilt r t))
      (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ ht)
    exact h'.comp (f := fun u : I => linCoeff A n B (tilt r u)) (hm.continuousAt (x := t))
  have hr : Continuous (fun t : I => invRow A n B (tilt r t)) :=
    hd.sub (((hd.matrix_mul continuous_const).matrix_mul hl).matrix_mul
      (continuous_const.matrix_mul hd))
  exact ⟨continuousOn_iff_continuous_domRestrict.mpr (hl.matrix_trace.div_const _),
    continuousOn_iff_continuous_domRestrict.mpr (hr.matrix_trace.div_const _)⟩

theorem start_col (A : Matrix ι κ ℝ) (n : ℝ) (hb : ∀ j, 0 < B j) (r : ι → ℝ) :
    invCol A n B (tilt r 0) = diagonal B := by
  apply Matrix.inv_eq_right_inv
  simp only [linCoeff,coefficient,tilt,zero_mul,diagonalCost,avg,Finset.sum_const_zero,
    zero_div,sub_zero,Function.comp_def,penalty,diagonal_zero,Matrix.mul_zero,Matrix.zero_mul,
    add_zero,diagonal_mul_diagonal,one_div,inv_mul_cancel₀ (hb _).ne',diagonal_one]

theorem start_row (A : Matrix ι κ ℝ) (n : ℝ) (B : κ → ℝ) (r : ι → ℝ) :
    invRow A n B (tilt r 0) = 0 := by
  simp only [invRow,rowResolvent,rowMap,Function.comp_def,penalty,tilt,
    zero_mul,zero_div,diagonal_zero,Matrix.zero_mul,sub_zero]


omit [DecidableEq ι] [DecidableEq κ] in
theorem TraceEquations.mono {s e t ε' : ℝ} (h : TraceEquations n ε B r t s e)
    (hle : ε ≤ ε') : TraceEquations n ε' B r t s e := by
  obtain ⟨z,w,hz,hw,he,hs⟩ := h
  exact ⟨z,w,fun i => (hz i).trans hle,fun j => (hw j).trans hle,he,hs⟩

/-- A single tolerance for all dimensions and all deterministic weights.
The term from the trace update is explicit. -/
theorem fixed_trace_accuracy (hp : η ∈ Set.Ioc (0 : ℝ) (1/2))
    {δ : ℝ} (hd : 0 < δ) :
    ∃ ε > 0, ∀ {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
      {A : Matrix ι κ ℝ} {n K : ℝ} {B : κ → ℝ} {r : ι → ℝ},
      0 < n → (Fintype.card κ : ℝ) = n → Admissible n η B r →
      0 ≤ K → 2*√K/n ≤ ε →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, InverseBounds A n K B (tilt r t)) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, DeletedForms A n ε B (tilt r t)) →
      |(invCol A n B r).trace/n-1| < δ ∧ |(invRow A n B r).trace/n-avg n r| < δ := by
  obtain ⟨ε,he,h⟩ := branch_accuracy hp hd
  refine ⟨ε/2,half_pos he,?_⟩
  intro ι κ _ _ _ _ A n K B r hn hc had hk hsmall hi hf
  obtain ⟨hs,hr⟩ := trace_continuous hp.1 had hi
  have hl0 : (invCol A n B (tilt r 0)).trace/n = 1 := by
    rw [start_col A n (had.column_pos hp.1),trace_diagonal]
    exact had.mean
  have hr0 : (invRow A n B (tilt r 0)).trace/n = 0 := by rw [start_row,trace_zero,zero_div]
  have heq := h hn hc had hs hr hl0 hr0
    (fun t ht => ((hf t ht).equations hn hk hp.1 had ht (hi t ht)).mono (by linarith))
    1 ⟨zero_le_one,le_rfl⟩
  simpa only [show tilt r 1 = r from funext fun i => one_mul (r i),one_mul] using heq

end RegularCapacity.Spectral
end
