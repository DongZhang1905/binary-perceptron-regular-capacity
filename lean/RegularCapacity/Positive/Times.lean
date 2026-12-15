import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Tactic.Linarith

/-!
# Geometric observation times and prediction errors
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Positive

open MeasureTheory Set Filter Topology
open ProbabilityTheory

def width (n : ℕ) : ℝ := (1/16)^n
def level (n : ℕ) : ℝ := (1/2)^n
def instant (n : ℕ) := 1-width n

theorem width_pos (n : ℕ) : 0 < width n := by unfold width; positivity
theorem level_pos (n : ℕ) : 0 < level n := by unfold level; positivity
theorem width_step (n : ℕ) : width (n+1) = width n/16 := by
  unfold width
  rw [pow_succ]; ring
theorem level_step (n : ℕ) : level (n+1) = level n/2 := by
  unfold level
  rw [pow_succ]; ring

theorem level_fourth (n : ℕ) : level n^4 = width n := by
  rw [level,width,← pow_mul,mul_comm, pow_mul]
  norm_num

theorem valid (n : ℕ) : instant n ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (pow_le_one₀ (by norm_num : 0 ≤ (1:ℝ)/16) (by norm_num)),
    sub_le_self _ (width_pos n).le⟩

theorem ordered (n : ℕ) : instant n ≤ instant (n+1) := by
  rw [instant,instant,width_step]
  linarith [width_pos n]

theorem to_zero : Tendsto width atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

def clock (n : ℕ) : NNReal := ⟨instant n,(valid n).1⟩

theorem clock_zero : clock 0 = 0 := by
  ext
  change instant 0 = 0
  simp [instant,width]

theorem increment_size (n : ℕ) :
    (nndist (clock (n+1) : ℝ) (clock n : ℝ) : ℝ) ≤ width n := by
  rw [coe_nndist,Real.dist_eq]
  change |instant (n+1)-instant n| ≤ _
  rw [abs_of_nonneg (sub_nonneg.mpr (ordered n)),instant,instant]
  linarith [width_pos (n+1)]

theorem last_size (n : ℕ) :
    (nndist ((1:NNReal) : ℝ) (clock n : ℝ) : ℝ) = width n := by
  rw [coe_nndist,Real.dist_eq,NNReal.coe_one]
  change |1-instant n| = _
  rw [instant,sub_sub_cancel,abs_of_pos (width_pos n)]

def leftOver (n : ℕ) (r : ℝ) := min (width n) (16*(1-r))

theorem leftOver_nonneg (n : ℕ) {r : ℝ} (hr : r ≤ 1) : 0 ≤ leftOver n r :=
  le_min (width_pos n).le (mul_nonneg (by norm_num) (sub_nonneg.mpr hr))

theorem leftOver_step (n : ℕ) (r : ℝ) : leftOver (n+1) r ≤ leftOver n r := by
  rw [leftOver,leftOver,width_step]
  exact min_le_min (by linarith [width_pos n]) le_rfl

theorem leftOver_drop (n : ℕ) {r : ℝ} (hr : r < instant (n+1)) :
    4*width n + 5*leftOver (n+1) r ≤ 5*leftOver n r := by
  rw [instant,width_step] at hr
  have he : leftOver n r = width n := min_eq_left (by linarith)
  have h : leftOver (n+1) r ≤ width (n+1) := min_le_left _ _
  rw [width_step] at h
  rw [he]
  linarith [width_pos n]
end RegularCapacity.Positive
end
