import RegularCapacity.Protection.Partial

/-!
# Geometric row and column clocks and the final shortened cell
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Protection

open MeasureTheory Filter Topology Set
open ProbabilityTheory Projection
open Real (exp log)
open scoped Real
variable {r u x z : ℝ}
variable {k i j n : ℕ}

def geom (n i : ℕ) := if i < n then 1 - q n ^ i else 1

theorem size (hn : 16 ≤ n) : (16:ℝ) ≤ n := by exact_mod_cast hn

theorem q_explicit (hn : 16 ≤ n) : q n = (n:ℝ)^((-2:ℝ)/n) := by
  rw [Real.rpow_def_of_pos (positive (size hn)),q]
  congr 1
  ring

theorem q_end (hn : 16 ≤ n) : q n ^ n = δ n := by
  have h := positive (size hn)
  rw [q,← Real.exp_nat_mul,show (n:ℝ)*(-2*log n/n) = -(log n+log n) by field_simp; ring,
    Real.exp_neg,Real.exp_add,Real.exp_log h,delta_eq (size hn),sq,one_div]

theorem start (hn : 16 ≤ n) : geom n 0 = 0 := by simp [geom,show 0 < n by omega]

theorem finish (n : ℕ) : geom n n = 1 := by simp [geom]

theorem geom_le (n i : ℕ) : geom n i ≤ 1 := by
  unfold geom
  split
  · exact sub_le_self _ (pow_nonneg (q_pos n).le _)
  exact le_rfl

theorem increasing (hn : 16 ≤ n) (hi : i < n) : geom n i < geom n (i+1) := by
  rw [geom,geom,ite_eq_left hi]
  have hp := pow_pos (q_pos n) i
  split
  · rw [pow_succ]
    exact sub_lt_sub_left (mul_lt_of_lt_one_right hp (q_lt (size hn))) _
  exact sub_lt_self _ hp

theorem order (hn : 16 ≤ n) : Monotone (geom n) := by
  apply monotone_nat_of_le_succ
  intro i
  by_cases h : i < n
  · exact (increasing hn h).le
  simp [geom,h,show ¬ i+1 < n by omega]

/-- The final node is 1, not the point obtained by the geometric recurrence. -/
theorem lag (hn : 16 ≤ n) (hi : i < n) :
    (1-δ n)*geom n (i+1) ≤ ε n + q n * geom n i := by
  have h : ε n + q n * geom n i = 1 - q n ^ (i+1) := by
    rw [geom,ite_eq_left hi,ε,pow_succ];ring
  rw [h]
  rcases (show i+1 ≤ n from hi).eq_or_lt with he|he
  · rw [he,finish,mul_one,q_end hn]
  rw [geom,ite_eq_left he]
  have hm : 0 ≤ 1-q n ^ (i+1) :=
    sub_nonneg.mpr (pow_le_one₀ (q_pos n).le (q_lt (size hn)).le)
  exact mul_le_of_le_one_left hm (sub_le_self _ (delta_pos _).le)

theorem locate {c : ℝ} (hn : 16 ≤ n) (hr : r ∈ Icc 0 c) :
    ∃ i < n, c*geom n i ≤ r ∧ r ≤ c*geom n (i+1) := by
  have h (k : ℕ) (hk : 0 < k) (he : r ≤ c*geom n k) :
      ∃ i < k, c*geom n i ≤ r ∧ r ≤ c*geom n (i+1) := by
    induction k with
    | zero => omega
    | succ k ih =>
      rcases le_total (c*geom n k) r with hl|hl
      · exact ⟨k,Nat.lt_succ_self k,hl,he⟩
      rcases (Nat.zero_le k).eq_or_lt with rfl|hpos
      · exact ⟨0,Nat.lt_succ_self _,by rw [start hn,mul_zero];exact hr.1,he⟩
      obtain ⟨i,hi,hh⟩ := ih hpos hl
      exact ⟨i,Nat.lt_succ_of_lt hi,hh⟩
  exact h n (by omega) (by rw [finish,mul_one]; exact hr.2)

theorem later_error {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G : Past E) (D : E) (h : r ≤ u) :
    ‖G.residual u D‖ ≤ ‖G.residual r D‖ :=
  Positive.best G u D _ (G.increasing h ((G.space r).starProjection_apply_mem D))

theorem trivial_error {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G : Past E) (D : E) (r : ℝ) : ‖G.residual r D‖ ≤ ‖D‖ := by
  simpa only [sub_zero] using Positive.best G r D 0 (G.space r).zero_mem

end RegularCapacity.Protection
end
