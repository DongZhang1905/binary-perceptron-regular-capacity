import RegularCapacity.RationalGrid.Mesh

/-!
# Matching the end horizon and its shift to the inverse mesh parameter
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.RationalGrid

open MeasureTheory Filter Topology Set
open GridEstimate GridObservation GridGame Mesh Projection Protection Canonical
open Real (exp log)
open scoped Real
variable {n m i j k : ℕ} {u x v r : ℝ}

def parameter (hm : 16 ≤ m) := √((ratio m ^ (cut hm+1))⁻¹)

theorem param_sq (hm : 16 ≤ m) :
    (parameter hm)^2 = (ratio m ^ (cut hm+1))⁻¹ :=
  Real.sq_sqrt (inv_nonneg.mpr (pow_pos (range hm).1 _).le)

theorem param_range (hm : 16 ≤ m) :
    parameter hm ∈ Icc ((m:ℝ)^2) (2*m^2) := by
  have hp := pos hm
  have h : 0 < ratio m ^ (cut hm+1) := pow_pos (range hm).1 _
  obtain ⟨hl,hu⟩ := power_bounds hm
  rw [one_div] at hu hl
  constructor
  · apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (show 0 ≤ parameter hm from Real.sqrt_nonneg _)
    rw [param_sq]
    exact (inv_inv _).symm.le.trans (inv_anti₀ h hu)
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
  rw [param_sq]
  exact (inv_anti₀ (by positivity) hl).trans_eq (inv_inv _)

theorem param_min (hm : 16 ≤ m) : 16 ≤ parameter hm := by
  have hh := size hm
  exact le_trans (by nlinarith) (param_range hm).1

theorem horizon (hm : 16 ≤ m) : δ (parameter hm) = ratio m ^ (cut hm+1) := by
  rw [delta_eq (param_min hm),param_sq,one_div,inv_inv]

theorem log_bound (hm : 16 ≤ m) : log (parameter hm) ≤ (m:ℝ)/2 := by
  have hp := pos hm
  have hh := Real.log_le_log (positive (param_min hm)) (param_range hm).2
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at hh
  push_cast at hh
  linarith only [hh,Real.log_two_lt_d9,(logs (size hm)).2,size hm]

theorem smaller {u} (hm : 16 ≤ m) (hu : u ≤ (m:ℝ)) :
    u / parameter hm ≤ 1/(m:ℝ) := by
  rw [div_le_div_iff₀ (positive (param_min hm)) (pos hm),one_mul]
  exact (mul_le_mul_of_nonneg_right hu (pos hm).le).trans
    (by rw [← sq];exact (param_range hm).1)

theorem shift (hm : 16 ≤ m) : buffer (parameter hm) ≤ 1/(m:ℝ) := by
  rw [buffer_eq (param_min hm)]
  apply smaller hm
  rw [← le_div_iff₀' (by norm_num : (0:ℝ) < 4)]
  apply (Real.sqrt_le_iff).mpr
  exact ⟨div_nonneg (pos hm).le (by norm_num),
    (log_bound hm).trans (by nlinarith [size hm])⟩

theorem ratio_le (hm : 16 ≤ m) : ratio m ≤ q (parameter hm) := by
  have hb := (eps_upper (parameter hm)).trans (smaller hm (u := 2*log (parameter hm))
    (by linarith only [log_bound hm]))
  rw [ε] at hb
  rw [ratio]
  exact sub_le_comm.mp hb

end RegularCapacity.RationalGrid
end

/-!
# Two-sided grid bounds with a rational geometric ratio
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.RationalGrid

open MeasureTheory Filter Topology Set
open GridEstimate GridObservation GridGame Mesh Projection Protection Canonical
open Real (exp log)
open scoped Real
variable {n m i j k : ℕ} {u x v r : ℝ}

theorem separation (hm : 16 ≤ m) :
    Separated (cut hm+1) (nodes m (cut hm)) (parameter hm) (ratio m) := by
  intro r hr
  let c := 1-δ (parameter hm)
  let t := nodes m (cut hm)
  have h (k : ℕ) (hk : 0 < k) (he : r ≤ c*t k) :
      ∃ i < k, c*t i ≤ r ∧ r ≤ c*t (i+1) := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hl : c*t k ≤ r
      · exact ⟨k,Nat.lt_succ_self k,hl,he⟩
      rcases (Nat.zero_le k).eq_or_lt with rfl|hpos
      · have h₀ : t 0 = 0 := (times hm).start
        exact ⟨0,Nat.lt_succ_self _,by rw [h₀,mul_zero];exact hr.1,he⟩
      obtain ⟨i,hi,hh⟩ := ih hpos (le_of_not_ge hl)
      exact ⟨i,Nat.lt_succ_of_lt hi,hh⟩
  have h₁ : t (cut hm+1) = 1 := ending _ _
  obtain ⟨i,hi,hl,hu⟩ := h (cut hm+1) (Nat.succ_pos _) (by rw [h₁,mul_one];exact hr.2)
  refine ⟨i,hi,hl,hu.trans ?_⟩
  have he : Delay.moved (ratio m) (nodes m (cut hm) i) = 1-ratio m ^ (i+1) := by
    rw [Delay.moved,interior m (Nat.le_of_lt_succ hi),pow_succ];ring
  rw [he]
  rcases (Nat.le_of_lt_succ hi).eq_or_lt with he|he
  · rw [he,h₁,mul_one];exact (congrArg (fun z => 1-z) (horizon hm)).le
  have ht : 0 ≤ t (i+1) := ((times hm).range (Nat.le_succ_of_le he)).1
  exact (mul_le_of_le_one_left ht (sub_le_self _ (delta_pos _).le)).trans_eq (interior m he)

def value (hm : 16 ≤ m) := A (times hm)

theorem product_value (hm : 16 ≤ m) : value hm =
    capacity (row (times hm).positive) (nodes m (cut hm)) (endpoint (times hm) (strict hm)) :=
  (gaussian_capacity (times hm) (strict hm)).symm

theorem denom_le (hm : 16 ≤ m) :
    denom (parameter hm) ≤ (1+√2/m)^2 := by
  have := buffer_pos (param_min hm)
  rw [denom,div_eq_mul_one_div]
  gcongr
  exact shift hm

theorem enclosure (hm : 16 ≤ m) :
    (ratio m)^4 / (1+√2/m)^2 * value hm ≤ Exact.value ∧ Exact.value ≤ value hm := by
  rw [Exact.equality]
  refine ⟨le_trans ?_ (general (times hm) (strict hm) (param_min hm)
    ⟨(range hm).1,ratio_le hm⟩ (separation hm)),grid_upper (times hm)⟩
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity)
    (denom_pos (param_min hm)) (denom_le hm)) (grid_pos _).le

end RegularCapacity.RationalGrid
end

/-!
# A simultaneous positive column vector from the explicit reserve path
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.RationalGrid

open MeasureTheory Filter Topology Set
open GridEstimate GridObservation GridGame Mesh Projection Protection Canonical
open Real (exp log)
open scoped Real
variable {n m i j k : ℕ} {u x v r : ℝ}

def base (m : ℕ) := (1/2:ℝ)/(m:ℝ)^5
def seed (m : ℕ) := (base m)/2

theorem base_pos (hm : 16 ≤ m) : 0 < base m := by
  have := pos hm
  unfold base;positivity

theorem seed_pos (hm : 16 ≤ m) : 0 < seed m := by
  have := base_pos hm
  unfold seed;positivity

theorem seed_eq (m : ℕ) : seed m = 1/(4*(m:ℝ)^5) := by rw [seed,base];ring

theorem suffix (hm : 16 ≤ m) (hi : i ≤ cut hm+1) :
    ((cut hm+1-i:ℕ):ℝ) * base m ≤ 1 - nodes m (cut hm) i := by
  let t := nodes m (cut hm)
  have h := Finset.sum_le_sum (s := Finset.Ico i (cut hm+1))
    (f := fun _ => base m) (g := fun j => t (j+1) - t j)
    (fun j hj => minimum hm (Finset.mem_Ico.mp hj).2)
  rw [Finset.sum_const,Nat.card_Ico,nsmul_eq_mul,Finset.sum_Ico_sub t hi] at h
  have he : t (cut hm+1) = 1 := ending _ _
  rw [he] at h
  exact h

theorem reserve (hm : 16 ≤ m) (hi : i ≤ cut hm) :
    (m:ℝ) * base m ≤ 1 - nodes m (cut hm) i := by
  have h := pos hm
  rw [base,show (m:ℝ) * (1/2 / (m:ℝ)^5) = 1/2/(m:ℝ)^4 by field_simp]
  exact (end_size hm).trans
    (sub_le_sub_left ((times hm).ordered _ _ hi (Nat.le_succ _)) _)

theorem cost_le (hm : 16 ≤ m) (hi : i ≤ cut hm+1) :
    ((cut hm+1-i:ℕ):ℝ) * seed m ^ 2 ≤ (1-nodes m (cut hm) i)^2/10 := by
  rcases hi.eq_or_lt with rfl|h
  · simp [ending]
  have hb := (base_pos hm).le
  have hv := (mul_le_mul_of_nonneg_right (size hm) hb).trans
    (reserve hm (Nat.le_of_lt_succ h))
  have hu := suffix hm h.le
  have hh := mul_le_mul hu hv (by positivity) (by linarith)
  rw [seed]
  linarith only [hh, sq_nonneg (1-nodes m (cut hm) i)]

theorem common (hm : 16 ≤ m) :
    (fun _ : Fin (cut hm+1) => seed m) ∈ body (cut hm+1) (nodes m (cut hm)) := by
  let g := fun _ : Fin (cut hm+1) => seed m
  apply (early_budget (times hm)).mpr
  refine ⟨fun i hi => ?_,RegularCapacity.Positive.examplePath,
    RegularCapacity.Positive.example_full,fun i hi => ?_⟩
  · rw [pad_eq _ hi];exact (seed_pos hm).le
  have he : savings (cut hm+1) (pad g) i = ((cut hm+1-i:ℕ):ℝ) * seed m ^ 2 := by
    rw [savings_sum _ hi]
    calc
      _ = ∑ _ ∈ Finset.Ico i (cut hm+1), seed m ^ 2 := by
        exact Finset.sum_congr rfl fun j hj => by rw [pad_eq _ (Finset.mem_Ico.mp hj).2]
      _ = _ := by rw [Finset.sum_const,Nat.card_Ico,nsmul_eq_mul]
  exact he.le.trans ((cost_le hm hi).trans
    (RegularCapacity.Positive.budget ((times hm).range hi)))

end RegularCapacity.RationalGrid
end
