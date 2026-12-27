import RegularCapacity.RationalScan.Pass

/-!
# An executable last-passing-index search on rational reports
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.RationalScan

open MeasureTheory Filter Topology Set
open RationalGrid Truncated
open scoped Real
variable {m i j k : ℕ} {b a : ℝ}
variable {lo : ℕ} {reports : ℕ → ℚ}

def point (m i : ℕ) : ℝ := (i:ℝ)/(2*m)

def Valid (hm : 16 ≤ m) (lo : ℕ) (reports : ℕ → ℚ) : Prop :=
  ∀ i, lo ≤ i → i ≤ 4*m → Accurate hm (point m i) (reports i : ℝ)

def Eligible (_hm : 16 ≤ m) (lo : ℕ) : Prop :=
  lo ≤ 4*m ∧ (m ≤ lo ∨ 32 ≤ m) ∧ (point m lo)^2 ≤ Canonical.value

end RegularCapacity.RationalScan
end

namespace RegularCapacity.RationalScan

def trial (m i : ℕ) : ℚ := i/(2*(m:ℚ))

def passing (m lo : ℕ) (reports : ℕ → ℚ) : Finset ℕ :=
  (Finset.Icc lo (4*m)).filter fun i => reports i ≤ 5/(m:ℚ)^9

def chosen (m lo : ℕ) (reports : ℕ → ℚ) := (passing m lo reports).sup id

def estimate (m lo : ℕ) (reports : ℕ → ℚ) : ℚ × ℚ :=
  let b := trial m (chosen m lo reports)
  ((1-1/(m:ℚ))^4 * (1-24/(m:ℚ)^4)^2 / (1+2/(m:ℚ))^2 * b^2,
    (b+1/(2*(m:ℚ)))^2)

end RegularCapacity.RationalScan

noncomputable section
namespace RegularCapacity.RationalScan
open Set RationalGrid Truncated
variable {m i j k lo : ℕ} {reports : ℕ → ℚ}

theorem point_cast (m i : ℕ) : (trial m i : ℝ) = point m i := by
  simp [trial,point]

theorem member :
    i ∈ passing m lo reports ↔ lo ≤ i ∧ i ≤ 4*m ∧ (reports i : ℝ) ≤ 5/(m:ℝ)^9 := by
  have h : (reports i : ℝ) ≤ 5/(m:ℝ)^9 ↔ reports i ≤ 5/(m:ℚ)^9 := by
    rw [← Rat.cast_le (K := ℝ) (p := reports i) (q := 5/(m:ℚ)^9)]
    push_cast
    rfl
  rw [passing,Finset.mem_filter,Finset.mem_Icc,and_assoc,h]

theorem point_range (hm : 16 ≤ m) (hi : i ≤ 4*m) : point m i ∈ Icc (0:ℝ) 2 := by
  have hp := pos hm
  have hh : (i:ℝ) ≤ 4*(m:ℝ) := by exact_mod_cast hi
  exact ⟨by unfold point;positivity,(div_le_iff₀ (by positivity)).mpr (by linarith)⟩

theorem eligible (hm : 16 ≤ m) (hl : Eligible hm lo)
    (hv : Valid hm lo reports) (hi : lo ≤ i) (he : i ≤ 4*m)
    (ha : (point m i)^2 ≤ Canonical.value) : i ∈ passing m lo reports := by
  refine member.mpr ⟨hi,he,passes hm (point_range hm he) ?_ (hv i hi he) ha⟩
  refine hl.2.1.imp_left fun h => ?_
  have hp := pos hm
  have hi' : (m:ℝ) ≤ (i:ℝ) := by exact_mod_cast h.trans hi
  exact (le_div_iff₀ (by positivity)).mpr (by linarith)

theorem best (hm : 16 ≤ m) (hl : Eligible hm lo) (hv : Valid hm lo reports) :
    chosen m lo reports ∈ passing m lo reports := by
  have h : (passing m lo reports).Nonempty := ⟨lo,eligible hm hl hv le_rfl hl.1 hl.2.2⟩
  obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup (passing m lo reports) h id
  rw [chosen,he]
  exact hi

end RegularCapacity.RationalScan
end

/-!
# Endpoint selection uses no monotonicity assumption on rounding errors
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.RationalScan

open MeasureTheory Filter Topology Set
open RationalGrid Truncated
open scoped Real
variable {m i j k : ℕ} {b a : ℝ}
variable {lo : ℕ} {reports : ℕ → ℚ}

theorem one_more (m i : ℕ) : point m (i+1) = point m i + 1/(2*(m:ℝ)) := by
  simp [point,add_div]

theorem endpoint (hm : 16 ≤ m) : point m (4*m) = 2 := by
  have hp := pos hm
  rw [point]
  push_cast
  field_simp
  ring

theorem last_upper (hm : 16 ≤ m) (hl : Eligible hm lo) (hv : Valid hm lo reports) :
    Canonical.value ≤ upper m (point m (chosen m lo reports)) := by
  let j := chosen m lo reports
  obtain ⟨hlo,hj,_⟩ := member.mp (best hm hl hv)
  change Canonical.value ≤ upper m (point m j)
  rcases hj.eq_or_lt with he|he
  · rw [show j = 4*m from he,endpoint hm,upper]
    have h : 0 ≤ 1/(2*(m:ℝ)) := by positivity
    nlinarith only [Canonical.bounds.2,h,sq_nonneg (1/(2*(m:ℝ)))]
  rw [upper,← one_more]
  by_contra! h
  have hmem := eligible hm hl hv (hlo.trans (Nat.le_succ j)) (Nat.succ_le_of_lt he) h.le
  have hle : j+1 ≤ j := Finset.le_sup (f := id) hmem
  omega

theorem cast_estimate :
    ((estimate m lo reports).1 : ℝ) = lower m (point m (chosen m lo reports)) ∧
    ((estimate m lo reports).2 : ℝ) = upper m (point m (chosen m lo reports)) := by
  simp only [estimate,lower,upper,factor,ratio,loss]
  push_cast
  simp only [point_cast,and_self]

theorem enclosure (hm : 16 ≤ m) (hl : Eligible hm lo) (hv : Valid hm lo reports) :
    let p := estimate m lo reports
    (p.1 : ℝ) ≤ Exact.value ∧ Exact.value ≤ (p.2 : ℝ) ∧ p.2 - p.1 ≤ 64/(m:ℚ) := by
  intro p
  obtain ⟨ha,hb⟩ := cast_estimate (m := m) (lo := lo) (reports := reports)
  obtain ⟨hlo,hj,hp⟩ := member.mp (best hm hl hv)
  have hr := point_range hm hj
  rw [Exact.equality]
  refine ⟨ha.le.trans (passing_lower hm hr.1 (hv _ hlo hj) hp),
    (last_upper hm hl hv).trans_eq hb.symm,?_⟩
  have h := width hm hr
  rw [← hb,← ha] at h
  rw [← Rat.cast_le (K := ℝ)]
  push_cast
  exact h

theorem rational_interval (hk : 0 < k) (reports : ℕ → ℚ)
    (hv : Valid (m := 64*k) (by omega) 0 reports) :
    let p := estimate (64*k) 0 reports
    (p.1 : ℝ) ≤ Exact.value ∧ Exact.value ≤ (p.2 : ℝ) ∧ p.2 - p.1 ≤ 1/(k:ℚ) := by
  have hm : 16 ≤ 64*k := by omega
  have hl : Eligible hm 0 :=
    ⟨Nat.zero_le _,Or.inr (by omega),by simpa [point] using Canonical.maximum.1.1.le⟩
  have h := enclosure hm hl hv
  have he : (64:ℚ)/((64*k:ℕ):ℚ) = 1/k := by push_cast;ring
  rwa [he] at h

end RegularCapacity.RationalScan
end
