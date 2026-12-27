import RegularCapacity.NormalGrid.Kernel

/-!
# A uniform rational mesh for the standard normal
-/
set_option autoImplicit false
section
namespace RegularCapacity.NormalGrid

open Set
variable {m i j : ℕ} {x : ℝ}

def rad (m : ℕ) := 32*m
def gran (m : ℕ) := 8192*m^3
def size (m : ℕ) := rad m * gran m
def degree (m : ℕ) := 67108864*m^6

def gap (m : ℕ) : ℚ := 1 / (gran m : ℚ)
def buffer (m : ℕ) : ℚ := 1 / (256*(m:ℚ)^2)
def edge (m j : ℕ) : ℚ := ((j : ℚ) - size m)/(gran m:ℚ)
abbrev Bin (m : ℕ) := Fin (2*size m)

def representative (m : ℕ) (j : Bin m) : ℚ :=
  if j.val < size m then edge m j.val else edge m (j.val+1)

def power (m : ℕ) (j : Bin m) : ℚ :=
  (1 - (representative m j)^2/2/(degree m:ℚ))^(degree m)

end RegularCapacity.NormalGrid
end

/-!
# Relative and absolute resolutions of the mesh
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.NormalGrid

open Set
variable {m i j : ℕ} {x : ℝ}

theorem rad_pos (hm : 0 < m) : 0 < rad m := by unfold rad; positivity

theorem gran_pos (hm : 0 < m) : 0 < gran m := by unfold gran; positivity

theorem count (m : ℕ) : 2*size m = 524288*m^4 := by
  unfold size rad gran
  ring

theorem buffer_eq (m : ℕ) : (buffer m : ℝ) = 1/(256*(m:ℝ)^2) := by
  simp [buffer]

theorem gap_eq (m : ℕ) : (gap m : ℝ) = 1/(8192*(m:ℝ)^3) := by
  simp [gap,gran]

theorem buffer_pos (hm : 0 < m) : (0:ℝ) < buffer m := by rw [buffer_eq]; positivity

theorem gap_pos (hm : 0 < m) : (0:ℝ) < gap m := by rw [gap_eq]; positivity

theorem small (hm : 0 < m) : (buffer m : ℝ) ≤ 1/256 := by
  rw [buffer_eq]
  have hn : (1:ℝ) ≤ m := by exact_mod_cast hm
  exact one_div_le_one_div_of_le (by norm_num)
    (by nlinarith only [one_le_pow₀ hn (n := 2)])

theorem ratio (hm : 0 < m) : (gap m : ℝ) * rad m = buffer m := by
  rw [buffer_eq,gap_eq,rad]
  push_cast
  have hn : (0:ℝ) < m := by positivity
  field_simp
  ring

theorem gap_sq (hm : 0 < m) : (gap m : ℝ)^2 ≤ buffer m := by
  have hr : (1:ℝ) ≤ rad m := by exact_mod_cast rad_pos hm
  have hg : (gap m : ℝ) ≤ buffer m := (le_mul_of_one_le_right
    (gap_pos hm).le hr).trans_eq (ratio hm)
  exact (pow_le_of_le_one (gap_pos hm).le (hg.trans ((small hm).trans (by norm_num)))
    (by decide : (2:ℕ) ≠ 0)).trans hg

theorem cutoff (hm : 0 < m) : (1:ℝ) / (rad m:ℝ)^2 ≤ buffer m := by
  rw [rad,buffer_eq]
  push_cast
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_nonneg (m:ℝ)])

theorem degree_bounds (hm : 0 < m) :
    (rad m:ℝ)^2/2 ≤ degree m ∧ ((rad m:ℝ)^2/2)^2/degree m ≤ (buffer m:ℝ) := by
  have hn : (1:ℝ) ≤ m := by exact_mod_cast hm
  rw [rad,degree,buffer_eq]
  push_cast
  constructor
  · have h := mul_le_mul_of_nonneg_right (one_le_pow₀ hn (n := 4)) (sq_nonneg (m:ℝ))
    linarith only [h,sq_nonneg (m:ℝ)]
  field_simp
  norm_num

end RegularCapacity.NormalGrid
end

/-!
# A disjoint tiling with outward representatives
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.NormalGrid

open Set
variable {m i j : ℕ} {x : ℝ}

def boundary (m j : ℕ) : ℝ := edge m j

def region (m : ℕ) (j : Bin m) := Ioc (boundary m j.val) (boundary m (j.val+1))

theorem bd (m j : ℕ) : boundary m j = ((j:ℝ)-size m)/(gran m:ℝ) := by
  simp [boundary,edge]

theorem jump (m j : ℕ) : boundary m (j+1) - boundary m j = gap m := by
  rw [bd,bd,gap]
  push_cast
  ring

theorem bd_mono (hm : 0 < m) : StrictMono (boundary m) :=
  strictMono_nat_of_lt_succ fun j => sub_pos.mp ((gap_pos hm).trans_eq (jump m j).symm)

theorem ends (hm : 0 < m) :
    boundary m 0 = -(rad m:ℝ) ∧ boundary m (2*size m) = rad m := by
  have h : (0:ℝ) < gran m := by exact_mod_cast gran_pos hm
  rw [bd,bd,size]
  push_cast
  constructor <;> field_simp <;> ring

theorem middle (m : ℕ) : boundary m (size m) = 0 := by simp [bd]

theorem disjoint (hm : 0 < m) : Pairwise (Function.onFun Disjoint (region m)) := by
  have hs (i j : Bin m) (h : i < j) : Disjoint (region m i) (region m j) := by
    refine Set.disjoint_left.mpr fun _ hx hy => ?_
    exact (not_lt_of_ge (hx.2.trans ((bd_mono hm).monotone (show i.val+1 ≤ j.val from h)))) hy.1
  intro i j hij
  exact (lt_or_gt_of_ne hij).elim (hs i j) fun h => (hs j i h).symm

theorem cover (hm : 0 < m) : (⋃ i : Bin m, region m i) = Ioc (-(rad m:ℝ)) (rad m:ℝ) := by
  have h (k : ℕ) : (⋃ i : Fin k, Ioc (boundary m i.val) (boundary m (i.val+1))) =
      Ioc (boundary m 0) (boundary m k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Ioc_union_Ioc_eq_Ioc ((bd_mono hm).monotone (Nat.zero_le k))
        ((bd_mono hm).monotone (Nat.le_succ k)),← ih]
      ext z
      simp only [mem_iUnion,mem_union]
      constructor
      · rintro ⟨i,hi⟩
        induction i using Fin.lastCases with
        | last => exact Or.inr hi
        | cast j => exact Or.inl ⟨j,hi⟩
      rintro (⟨i,hi⟩ | hi)
      · exact ⟨i.castSucc,hi⟩
      · exact ⟨Fin.last _,hi⟩
  rw [← (ends hm).1,← (ends hm).2]
  exact h _

theorem rep_mem (hm : 0 < m) (j : Bin m) :
    |(representative m j:ℝ)| ≤ rad m := by
  have h : ∀ i ≤ 2*size m, |boundary m i| ≤ rad m := by
    intro i hi
    apply abs_le.mpr
    rw [← (ends hm).1,← (ends hm).2]
    exact ⟨(bd_mono hm).monotone (Nat.zero_le _),(bd_mono hm).monotone hi⟩
  unfold representative
  split
  · exact h _ j.isLt.le
  · exact h _ j.isLt

theorem distance (hm : 0 < m) {j : Bin m} (hx : x ∈ region m j) :
    |x| ≤ |(representative m j:ℝ)| ∧ |x - (representative m j:ℝ)| ≤ gap m := by
  have hl := hx.1.le
  have hu := hx.2
  have he := jump m j.val
  by_cases hj : j.val < size m
  · rw [representative,ite_eq_left hj]
    change |x| ≤ |boundary m j.val| ∧ |x - boundary m j.val| ≤ _
    have ha := ((bd_mono hm).monotone (Nat.succ_le_iff.mpr hj)).trans_eq (middle m)
    rw [abs_of_nonpos (hu.trans ha),abs_of_nonpos (hl.trans (hu.trans ha)),
      abs_of_nonneg (sub_nonneg.mpr hl)]
    exact ⟨neg_le_neg hl,by linarith only [hu,he]⟩
  rw [representative,ite_eq_right hj]
  change |x| ≤ |boundary m (j.val+1)| ∧ |x - boundary m (j.val+1)| ≤ _
  have ha := (middle m).symm.le.trans ((bd_mono hm).monotone (not_lt.mp hj))
  rw [abs_of_nonneg (ha.trans hl),abs_of_nonneg ((ha.trans hl).trans hu),
    abs_of_nonpos (sub_nonpos.mpr hu)]
  exact ⟨hu,by linarith only [hl,he]⟩

end RegularCapacity.NormalGrid
end
