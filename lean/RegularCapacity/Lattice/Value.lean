import RegularCapacity.Polytope.Enumerate

/-!
# A rational enclosure and a single value at any positive rational precision
-/
set_option autoImplicit false
section
namespace RegularCapacity.Lattice

open MeasureTheory Filter Topology Set
variable {k : ℕ} {ε : ℚ}

/-- This exact reference computation uses exhaustive elimination. The optimized
variant in `enclosure` accepts an arbitrary correct linear optimizer. -/
def interval (k : ℕ) := RationalGame.enclose (routine Polytope.solve) k

theorem contains (hk : 0 < k) :
    (↑(interval k).1 : ℝ) ≤ Exact.value ∧ Exact.value ≤ ↑(interval k).2 ∧
      (interval k).2 - (interval k).1 ≤ 1/(k:ℚ) :=
  enclosure hk Polytope.correctness

def index (ε : ℚ) := ⌈1/(2*ε)⌉₊

def estimate (ε : ℚ) :=
  let p := interval (index ε)
  (p.1+p.2)/2

theorem width (hε : 0 < ε) : 0 < index ε ∧ 1/(index ε:ℚ) ≤ 2*ε := by
  have h : (1:ℚ)/(2*ε) ≤ index ε := Nat.le_ceil _
  have hp : (0:ℚ) < index ε := lt_of_lt_of_le (by positivity) h
  exact ⟨by exact_mod_cast hp,by rw [div_le_iff₀ hp,mul_comm];exact (div_le_iff₀ (by positivity)).mp h⟩

theorem estimate_correct (hε : 0 < ε) :
    |(estimate ε:ℝ) - Exact.value| ≤ (ε:ℝ) := by
  obtain ⟨hk,hk'⟩ := width hε
  obtain ⟨hl,hu,hd⟩ := contains hk
  have hh := Rat.cast_le (K := ℝ) |>.mpr (hd.trans hk')
  push_cast at hh
  rw [estimate]
  push_cast
  exact abs_le.mpr ⟨by linarith only [hl,hu,hh],by linarith only [hl,hu,hh]⟩

end RegularCapacity.Lattice
end
