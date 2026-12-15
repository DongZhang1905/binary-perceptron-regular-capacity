import RegularCapacity.Initialization.Budget
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Tactic.FieldSimp

/-!
# Delayed orthonormal row directions

Work in a real inner product space, with the factor a absorbed into the
inner product. D i models the projection of the terminal correction at
time i. The input z i models the independent unit at the next step.
The formula uses D i and z i but no later projections or units.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Initialization

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {p w : ℕ → ℝ} {n k : ℕ} {δ : ℝ} {D z : ℕ → E}

structure RowData (D z : ℕ → E) (p : ℕ → ℝ) (n : ℕ) : Prop where
  project : ∀ i j, i ≤ j → j ≤ n → ⟪D j,D i⟫_ℝ = p i
  independent : ∀ j ≤ n, ∀ i < n, ⟪D j,z i⟫_ℝ = 0
  units : ∀ i < n, ∀ j < n, ⟪z i,z j⟫_ℝ = if i = j then 1 else 0

/-- Lean's real division is total. For r = 0 the expression reduces to z. -/
def mix (b r : ℝ) (L z : E) := (b/r) • L + Real.sqrt (1-b^2/r) • z

theorem mix_zero (b : ℝ) (L z : E) : mix b 0 L z = z := by simp [mix]

theorem mix_project {b r : ℝ} {L z x : E} (hb : b^2 ≤ r)
    (hl : ⟪x,L⟫_ℝ = r) (hz : ⟪x,z⟫_ℝ = 0) : ⟪x,mix b r L z⟫_ℝ = b := by
  rw [mix,inner_add_right,real_inner_smul_right,real_inner_smul_right,hl,hz,mul_zero,add_zero]
  by_cases hr : r = 0
  · have : b = 0 := by nlinarith [sq_nonneg b]
    simp [this]
  · exact div_mul_cancel₀ b hr

theorem mix_unit {b r : ℝ} {L z : E} (hb : b^2 ≤ r)
    (hl : ⟪L,L⟫_ℝ = r) (hz : ⟪z,z⟫_ℝ = 1) (ho : ⟪z,L⟫_ℝ = 0) :
    ⟪mix b r L z,mix b r L z⟫_ℝ = 1 := by
  rcases (sq_nonneg b).trans hb |>.eq_or_lt with hr|hr
  · rw [← hr, mix_zero, hz]
  have hs := Real.sq_sqrt (sub_nonneg.mpr ((div_le_one hr).mpr hb))
  have he : ⟪z,mix b r L z⟫_ℝ = Real.sqrt (1-b^2/r) := by
    simp only [mix,inner_add_right,real_inner_smul_right,ho,hz,mul_zero,mul_one,zero_add]
  have hm := mix_project hb hl ((real_inner_comm z L).trans ho)
  calc
    _ = b/r * b + (Real.sqrt (1-b^2/r))^2 := by
      conv_lhs => lhs; unfold mix
      rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,hm,he,sq (Real.sqrt _)]
    _ = 1 := by rw [hs]; field_simp; ring

def approxRow (p w : ℕ → ℝ) (D z : ℕ → E) : ℕ → E
  | 0 => 0
  | i+1 => let A := approxRow p w D z i
           A + coeff p w i • mix (coeff p w i) (residual p w i) (D i - A) (z i)

def direction (p w : ℕ → ℝ) (D z : ℕ → E) (i : ℕ) :=
  mix (coeff p w i) (residual p w i) (D i - approxRow p w D z i) (z i)

theorem approx_succ (p w : ℕ → ℝ) (D z : ℕ → E) (i : ℕ) :
    approxRow p w D z (i+1) = approxRow p w D z i + coeff p w i • direction p w D z i := rfl

theorem approx_sum (p w : ℕ → ℝ) (D z : ℕ → E) (k : ℕ) :
    approxRow p w D z k = ∑ i ∈ Finset.range k, coeff p w i • direction p w D z i := by
  induction k with
  | zero => simp [approxRow]
  | succ i ih => rw [approx_succ,Finset.sum_range_succ,ih]

/-- Membership in any information subspace containing just the available data. -/
theorem direction_past (p w : ℕ → ℝ) (V : Submodule ℝ E)
    (hD : ∀ i ≤ k, D i ∈ V) (hz : ∀ i ≤ k, z i ∈ V) :
    direction p w D z k ∈ V := by
  have hA : approxRow p w D z k ∈ V := by
    induction k with
    | zero => exact V.zero_mem
    | succ i ih =>
      have ha := ih (fun j hj => hD j (by omega)) (fun j hj => hz j (by omega))
      rw [approx_succ]
      exact V.add_mem ha (V.smul_mem _ (V.add_mem
        (V.smul_mem _ (V.sub_mem (hD i (by omega)) ha)) (V.smul_mem _ (hz i (by omega)))))
  exact V.add_mem (V.smul_mem _ (V.sub_mem (hD k le_rfl) hA)) (V.smul_mem _ (hz k le_rfl))


section Construction

local notation "U" => direction p w D z
local notation "A" => approxRow p w D z
local notation "b" => coeff p w

private structure Prefix (p w : ℕ → ℝ) (D z : ℕ → E) (n k : ℕ) : Prop where
  gram : ∀ i < k, ∀ j < k, ⟪direction p w D z i,direction p w D z j⟫_ℝ = if i = j then 1 else 0
  projected : ∀ i < k, ∀ j, i ≤ j → j ≤ n → ⟪D j,direction p w D z i⟫_ℝ = coeff p w i
  fresh : ∀ i < k, ∀ j, i < j → j < n → ⟪z j,direction p w D z i⟫_ℝ = 0

private theorem projection_residual (h : Budget p w n δ) (hd : RowData D z p n)
    (hk : k ≤ n) (s : Prefix p w D z n k) :
    (∀ j, k ≤ j → j ≤ n → ⟪D j,D k - A k⟫_ℝ = residual p w k) ∧
    (∀ i < k, ⟪U i,D k - A k⟫_ℝ = 0) ∧
    ⟪D k - A k,D k - A k⟫_ℝ = residual p w k ∧
    ∀ j, k ≤ j → j < n → ⟪z j,D k - A k⟫_ℝ = 0 := by
  have proj : ∀ j, k ≤ j → j ≤ n → ⟪D j,D k - A k⟫_ℝ = residual p w k := by
    intro j hj hjn
    rw [inner_sub_right,hd.project k j hj hjn,approx_sum,inner_sum,residual,← h.sum_sq hk]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hik := Finset.mem_range.mp hi
    rw [real_inner_smul_right,s.projected i hik j (hik.le.trans hj) hjn, sq]
  have orth : ∀ i < k, ⟪U i,D k - A k⟫_ℝ = 0 := by
    intro i hi
    rw [inner_sub_right, real_inner_comm (D k),s.projected i hi k hi.le hk,approx_sum,inner_sum]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)]
    · rw [real_inner_smul_right,s.gram i hi i hi,ite_eq_left rfl,mul_one,sub_self]
    · intro j hj hji
      rw [real_inner_smul_right,s.gram i hi j (Finset.mem_range.mp hj),
        ite_eq_right (Ne.symm hji),mul_zero]
  refine ⟨proj,orth,?_,?_⟩
  · rw [inner_sub_left, proj k le_rfl hk]
    have ha : ⟪A k,D k - A k⟫_ℝ = 0 := by
      let L := D k - A k
      change ⟪A k,L⟫_ℝ = 0
      rw [approx_sum,sum_inner]
      exact Finset.sum_eq_zero fun i hi => by
        rw [real_inner_smul_left,show ⟪U i,L⟫_ℝ = 0 from orth i (Finset.mem_range.mp hi),mul_zero]
    rw [ha,sub_zero]
  · intro j hj hjn
    rw [inner_sub_right,real_inner_comm (D k),hd.independent k hk j hjn,approx_sum,inner_sum]
    rw [Finset.sum_eq_zero, sub_zero]
    intro i hi
    have hik := Finset.mem_range.mp hi
    rw [real_inner_smul_right,s.fresh i hik j (lt_of_lt_of_le hik hj) hjn,mul_zero]


private theorem prefix_valid (h : Budget p w n δ) (hd : RowData D z p n)
    (hk : k ≤ n) : Prefix p w D z n k := by
  induction k with
  | zero => exact ⟨by simp,by simp,by simp⟩
  | succ k ih =>
    have s := ih (Nat.le_of_succ_le hk)
    obtain ⟨proj,orth,len,indep⟩ := projection_residual h hd (Nat.le_of_succ_le hk) s
    have hb : (b k)^2 ≤ residual p w k := by rw [h.coeff_sq hk]; exact min_le_right _ _
    have unit : ⟪U k,U k⟫_ℝ = 1 :=
      mix_unit hb len ((hd.units k hk k hk).trans (ite_eq_left rfl)) (indep k le_rfl hk)
    have past : ∀ i < k, ⟪U i,U k⟫_ℝ = 0 := by
      intro i hi
      have hz : ⟪U i,z k⟫_ℝ = 0 := (real_inner_comm _ _).trans (s.fresh i hi k hi hk)
      change ⟪U i,mix (b k) (residual p w k) (D k - A k) (z k)⟫_ℝ = 0
      rw [mix,inner_add_right,real_inner_smul_right,real_inner_smul_right,orth i hi,hz]
      ring
    constructor
    · intro i hi j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl <;>
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj|rfl
      · exact s.gram i hi j hj
      · exact (past i hi).trans (ite_eq_right hi.ne).symm
      · rw [real_inner_comm,past j hj,ite_eq_right hj.ne']
      · exact unit.trans (ite_eq_left rfl).symm
    · intro i hi j hij hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
      · exact s.projected i hi j hij hj
      · exact mix_project hb (proj j hij hj) (hd.independent j hj _ hk)
    · intro i hi j hij hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
      · exact s.fresh i hi j hij hj
      · change ⟪z j,mix (b i) (residual p w i) (D i - A i) (z i)⟫_ℝ = 0
        rw [mix,inner_add_right,real_inner_smul_right,real_inner_smul_right,
          indep j hij.le hj,hd.units j hj i hk,ite_eq_right hij.ne']
        ring

/-- The orthonormal directions have the prescribed terminal correlations,
and the squared error is exactly the delayed deficit. -/
theorem row_initialization (h : Budget p w n δ) (hd : RowData D z p n) :
    Orthonormal ℝ (fun i : Fin n => U i.val) ∧
    (∀ i < n, ⟪D n,U i⟫_ℝ = b i) ∧
    ‖D n - ∑ i ∈ Finset.range n, b i • U i‖^2 = residual p w n ∧
    residual p w n ≤ δ := by
  have s := prefix_valid h hd (le_refl n)
  refine ⟨orthonormal_iff_ite.mpr ?_,fun i hi => s.projected i hi n hi.le le_rfl,?_,h.lag⟩
  · intro i j
    simpa only [Fin.ext_iff] using s.gram i.val i.isLt j.val j.isLt
  · rw [← approx_sum,← real_inner_self_eq_norm_sq]
    exact (projection_residual h hd (le_refl n) s).2.2.1

end Construction
end RegularCapacity.Initialization
end
