import RegularCapacity.Stationary.Data

/-!
# Kernel checks of the stationary data

Every arithmetic comparison below reduces inside Lean. The generator
and the separate floating-point computation are outside the proof.
-/

set_option autoImplicit false

namespace RegularCapacity.Stationary

theorem cells_length : cells.length = 170 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cells_pass : cells.all Cell.good = true := by decide +kernel

theorem cell_good (c : Cell) (hc : c ∈ cells) : c.good = true :=
  (List.all_eq_true.mp cells_pass) c hc

set_option maxRecDepth 8192 in
theorem joins_pass :
    ((cells.zip cells.tail).all (fun p => p.1.matchesNext p.2)) = true := by
  decide +kernel

theorem joined (c d : Cell) (h : (c,d) ∈ cells.zip cells.tail) :
    c.k + 1 = d.k ∧ c.r = d.l ∧ c.v.a5 = d.v.a0 ∧
      c.v.a5 - c.v.a4 = d.v.a1 - d.v.a0 := by
  have p : c.matchesNext d = true := (List.all_eq_true.mp joins_pass) (c,d) h
  simpa only [Cell.matchesNext, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using p

def firstCell := cells[0]'(by rw [cells_length]; decide)
def lastCell := cells[169]'(by rw [cells_length]; decide)

theorem first_conditions :
    firstCell.k = 11 ∧ firstCell.l = 0 ∧ firstCell.r = 0 := by decide +kernel

theorem last_conditions :
    lastCell.k = 180 ∧ lastCell.r = volDen ∧
    1448000 * (lastCell.v.a5 - lastCell.v.a4) = -29561 * lastCell.v.a5 := by
  decide +kernel

end RegularCapacity.Stationary
