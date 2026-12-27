import RegularCapacity.GridEstimate.Combine

/-!
# Selecting a rational geometric mesh with polynomially many nodes
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.RationalGrid

open MeasureTheory Filter Topology Set
open GridEstimate GridObservation GridGame Mesh Projection Protection Canonical
open Real (exp log)
open scoped Real
variable {n m i j k : ℕ} {u x v r : ℝ}

def ratio (m : ℕ) := 1 - 1/(m:ℝ)
def target (m : ℕ) := 1 / (m:ℝ)^4

theorem pos (hm : 16 ≤ m) : 0 < (m:ℝ) := positive (size hm)

theorem range (hm : 16 ≤ m) : ratio m ∈ Ioo (0:ℝ) 1 := by
  have hp := pos hm
  have h : 1/(m:ℝ) < 1 := (div_lt_one hp).mpr (by linarith [size hm])
  exact ⟨sub_pos.mpr h,sub_lt_self _ (by positivity)⟩

theorem ratio_lb (hm : 16 ≤ m) : 1/2 ≤ ratio m := by
  rw [ratio,le_sub_comm,div_le_iff₀ (pos hm)]
  linarith [size hm]

theorem target_pos (hm : 16 ≤ m) : 0 < target m := by
  have := pos hm; unfold target; positivity

theorem target_lt (hm : 16 ≤ m) : target m < 1 := by
  have hh : 1 < (m:ℝ)^4 := one_lt_pow₀ (by linarith [size hm]) (by decide)
  exact (div_lt_one (pow_pos (pos hm) _)).mpr hh

theorem cutoff_exists (hm : 16 ≤ m) : ∃ k : ℕ, (ratio m)^k ≤ target m :=
  ((tendsto_pow_atTop_nhds_zero_of_lt_one (range hm).1.le (range hm).2).eventually_le_const
    (target_pos hm)).exists

/-- Index of the last interior point, so the number of cells is one larger. -/
def cut (hm : 16 ≤ m) := Nat.find (cutoff_exists hm)

theorem hits (hm : 16 ≤ m) : (ratio m)^(cut hm) ≤ target m :=
  Nat.find_spec (cutoff_exists hm)

theorem cut_pos (hm : 16 ≤ m) : 0 < cut hm := by
  by_contra! h
  have hh := hits hm
  rw [Nat.eq_zero_of_le_zero h,pow_zero] at hh
  exact (target_lt hm).not_ge hh

theorem before (hm : 16 ≤ m) : target m < ratio m ^ (cut hm-1) :=
  lt_of_not_ge (Nat.find_min (cutoff_exists hm) (show cut hm-1 < cut hm from
    Nat.sub_lt (cut_pos hm) (by decide)))

theorem previous (hm : 16 ≤ m) : ratio m * target m ≤ ratio m ^ cut hm := by
  have h := mul_lt_mul_of_pos_left (before hm) (range hm).1
  rw [mul_comm _ (_ ^ _),← pow_succ,Nat.sub_add_cancel (cut_pos hm)] at h
  exact h.le

theorem count (hm : 16 ≤ m) : (cut hm:ℝ) + 1 ≤ 4*m*log (m:ℝ)+2 := by
  have hp := pos hm
  have h := Real.log_lt_log (target_pos hm) (before hm)
  rw [target,Real.log_div one_ne_zero (by positivity),Real.log_one,Real.log_pow,Real.log_pow,
    Nat.cast_sub (cut_pos hm),Nat.cast_one] at h
  push_cast at h
  have he := Real.log_le_sub_one_of_pos (range hm).1
  rw [ratio,sub_right_comm,sub_self,zero_sub] at he
  have hc : (1:ℝ) ≤ cut hm := by exact_mod_cast cut_pos hm
  have hv : log (ratio m) ≤ -(1/(m:ℝ)) := he
  have hu := mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hc)
  have hh : ((cut hm:ℝ)-1)/m ≤ 4*log m := by
    rw [div_eq_mul_one_div]
    linarith only [h,hu]
  linarith only [(div_le_iff₀ hp).mp hh]

theorem polynomial (hm : 16 ≤ m) : cut hm+1 ≤ m^2+2 := by
  have h := mul_le_mul_of_nonneg_left (logs (size hm)).2 (pos hm).le
  have he : (cut hm:ℝ)+1 ≤ m^2+2 := by
    linarith only [h,count hm,sq_nonneg (m:ℝ)]
  exact_mod_cast he

theorem last_lower (hm : 16 ≤ m) : 1/2 / (m:ℝ)^4 ≤ ratio m ^ cut hm := by
  apply le_trans _ (previous hm)
  rw [← mul_one_div]
  exact mul_le_mul_of_nonneg_right (ratio_lb hm) (target_pos hm).le

theorem power_bounds (hm : 16 ≤ m) :
    1/((2:ℝ)*m^2)^2 ≤ ratio m ^ (cut hm+1) ∧
    ratio m ^ (cut hm+1) ≤ 1/((m:ℝ)^2)^2 := by
  rw [pow_succ]
  refine ⟨le_trans ?_ (mul_le_mul (last_lower hm) (ratio_lb hm) (by norm_num)
      (pow_pos (range hm).1 _).le),?_⟩
  · rw [mul_pow,← pow_mul]; exact le_of_eq (by ring)
  rw [← pow_mul]
  exact (mul_le_of_le_one_right (pow_pos (range hm).1 _).le (range hm).2.le).trans (hits hm)

end RegularCapacity.RationalGrid
end

/-!
# A common lower bound on all cell lengths and a rational realization
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.RationalGrid

open MeasureTheory Filter Topology Set
open GridEstimate GridObservation GridGame Mesh Projection Protection Canonical
open Real (exp log)
open scoped Real
variable {n m i j k : ℕ} {u x v r : ℝ}

def nodes (m k i : ℕ) := if i ≤ k then 1 - ratio m ^ i else 1

def rational (m k i : ℕ) : ℚ :=
  if i ≤ k then 1 - (1 - 1/(m:ℚ))^i else 1

theorem real_nodes (m k i : ℕ) : (rational m k i : ℝ) = nodes m k i := by
  simp [rational,nodes,ratio,apply_ite Rat.cast]

theorem interior (m : ℕ) (hi : i ≤ k) : nodes m k i = 1 - ratio m ^ i :=
  ite_eq_left hi

theorem ending (m k : ℕ) : nodes m k (k+1) = 1 := by simp [nodes]

theorem difference (m : ℕ) (hi : i < k) :
    nodes m k (i+1) - nodes m k i = ratio m ^ i * (1/(m:ℝ)) := by
  rw [interior m (show i+1 ≤ k from hi),interior m hi.le,pow_succ,ratio]
  ring

theorem minimum (hm : 16 ≤ m) (hi : i < cut hm+1) :
    1/2 / (m:ℝ)^5 ≤ nodes m (cut hm) (i+1) - nodes m (cut hm) i := by
  have hh : 1/2 / (m:ℝ)^5 = (1/2 / (m:ℝ)^4) * (1/m) := by ring
  have hp := pos hm
  rw [hh]
  rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|h
  · rw [ending,interior m le_rfl,sub_sub_cancel]
    refine le_trans ?_ (last_lower hm)
    exact mul_le_of_le_one_right (by positivity) ((div_le_one hp).mpr (by linarith [size hm]))
  rw [difference m h]
  exact mul_le_mul_of_nonneg_right ((last_lower hm).trans
    (pow_le_pow_of_le_one (range hm).1.le (range hm).2.le h.le)) (by positivity)

theorem strict (hm : 16 ≤ m) : Strict (cut hm+1) (nodes m (cut hm)) := by
  have := pos hm
  intro i hi
  exact sub_pos.mp (lt_of_lt_of_le (by positivity) (minimum hm hi))

theorem times (hm : 16 ≤ m) : Times (cut hm+1) (nodes m (cut hm)) where
  positive := by omega
  start := by simp [nodes]
  finish := ending m _
  ordered i j h _ := by
    have hmono : Monotone (nodes m (cut hm)) := by
      apply monotone_nat_of_le_succ
      intro i
      by_cases h : i ≤ cut hm
      · exact (strict hm _ (Nat.lt_succ_of_le h)).le
      simp [nodes,h,show ¬ i+1 ≤ cut hm by omega]
    exact hmono h

theorem end_size (hm : 16 ≤ m) :
    1/2 / (m:ℝ)^4 ≤ 1 - nodes m (cut hm) (cut hm) := by
  rw [interior m le_rfl,sub_sub_cancel]
  exact last_lower hm

end RegularCapacity.RationalGrid
end
