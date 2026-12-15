import RegularCapacity.Stationary.Derivatives

/-!
# Matching of the polynomial pieces

At each internal knot the two extensions have the same height and first
derivative. The volatility is continuous. At the first and last knots
the endpoint data are those of the zero and unit volatility regions.
-/

set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Stationary

namespace Cell

@[simp] theorem time_left (c : Cell) : c.localTime c.left = 0 := by
  unfold localTime left
  ring

@[simp] theorem time_right (c : Cell) : c.localTime c.right = 1 := by
  unfold localTime right
  ring

@[simp] theorem eval_left (c : Cell) : c.H c.left = (c.v.a0:ℝ) / heightDen := by
  simp [H, P5.eval, height]

@[simp] theorem eval_right (c : Cell) : c.H c.right = (c.v.a5:ℝ) / heightDen := by
  simp [H, P5.eval, height]

@[simp] theorem eval_first_left (c : Cell) :
    c.H₁ c.left = 200 * ((c.v.a1 - c.v.a0 : ℤ):ℝ) / heightDen := by
  simp [H₁, first, P4.eval]

@[simp] theorem eval_first_right (c : Cell) :
    c.H₁ c.right = 200 * ((c.v.a5 - c.v.a4 : ℤ):ℝ) / heightDen := by
  simp [H₁, first, P4.eval]

@[simp] theorem σ_left (c : Cell) : c.σ c.left = (c.l:ℝ) / volDen := by
  simp [σ]

@[simp] theorem σ_right (c : Cell) : c.σ c.right = (c.r:ℝ) / volDen := by
  simp [σ]

theorem join_at_knot {c d : Cell} (h : (c,d) ∈ cells.zip cells.tail) :
    c.right = d.left ∧ c.H c.right = d.H d.left ∧
    deriv c.H c.right = deriv d.H d.left ∧ c.σ c.right = d.σ d.left := by
  obtain ⟨hk,hs,hv,hd⟩ := joined c d h
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [right, left, ← hk, Int.cast_add, Int.cast_one]
  · rw [eval_left, eval_right, hv]
  · rw [deriv_H, deriv_H, eval_first_left, eval_first_right, hd]
  · rw [σ_left, σ_right, hs]

theorem width (c : Cell) : c.right - c.left = 1 / 40 := by
  unfold left right
  ring

end Cell

theorem zero_region :
    firstCell.left = 11/40 ∧ firstCell.right = 3/10 ∧ ∀ y, firstCell.σ y = 0 := by
  obtain ⟨h₁,h₂,h₃⟩ := first_conditions
  norm_num [Cell.left, Cell.right, Cell.σ, h₁,h₂,h₃]

theorem last_knot : lastCell.right = 181/40 := by
  norm_num [Cell.right, last_conditions.1]

theorem last_volatility : lastCell.σ lastCell.right = 1 := by
  rw [Cell.σ_right, last_conditions.2.1, div_self volDen_pos.ne']

theorem last_pos : 0 < lastCell.H lastCell.right := by
  have h : lastCell ∈ cells := List.getElem_mem _
  refine Cell.H_pos (cell_good _ h) ⟨?_,le_rfl⟩
  linarith [lastCell.width]

theorem last_slope :
    deriv lastCell.H lastCell.right =
    lastCell.H lastCell.right * (2 / lastCell.right - lastCell.right) := by
  rw [Cell.deriv_H, Cell.eval_first_right, Cell.eval_right, last_knot]
  have eq := congrArg (fun x : ℤ => (x:ℝ)) last_conditions.2.2
  push_cast at eq ⊢
  have hd := heightDen_pos.ne'
  field_simp
  linarith

end RegularCapacity.Stationary
