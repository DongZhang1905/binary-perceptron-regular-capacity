import RegularCapacity.Ito.Second
import RegularCapacity.GaussianPath.Accumulated

/-!
# Testing a family of correlated coordinates with one smooth function
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open ProbabilityTheory Obstruction Matrix Spectral
open scoped Real
universe u
variable {e : Experiment.{u}} {s t : ℝ}
open Step
variable {R B : ℝ}
open Columns Ito
variable {ι : Type*} [Fintype ι] {C D : ℝ}
variable {Z M d q : ι → ℝ → Sample e → ℝ} {S : ι → ℝ → ℝ → Sample e → ℝ}
variable (T : Test)

def discrepancy (Z d q : ι → ℝ → Sample e → ℝ) (s t : ℝ) (w : Sample e) :=
  ∑ i, defect T (Z i) (d i) (q i) s t w

theorem Tested.defects (h : Tested e S B C)
    (hp : ∀ i, Process (law e) (info e) (Z i) (M i) (d i) (q i))
    (hi : ∀ i, ∀ {s t}, 0 ≤ s → s ≤ t → t ≤ 1 → M i t - M i s = S i s t)
    (hb : ∀ i u, u ∈ Icc (0:ℝ) 1 → ∀ w, ‖T.d (Z i u w)‖ ≤ B)
    (hd : ∀ i u, u ∈ Icc (0:ℝ) 1 → ∀ w, ‖T.dd (Z i u w)‖ ≤ D)
    (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1) :
    MemLp (discrepancy T Z d q s t) 2 (law e) ∧
    second (law e) (discrepancy T Z d q s t) ≤ (t-s)*C := by
  rcases ht.eq_or_lt with rfl|hh
  · have hz : discrepancy T Z d q s s = 0 := by
      ext w
      simp [discrepancy,defect,Ito.residual]
    rw [hz]
    exact ⟨MemLp.zero,by simp [second]⟩
  have hm := subgrid_mesh hs ht hr (hh.trans_le hr)
  have h₀ (k) : subgrid s t k 0 = s := by simp [subgrid,grid]
  have h₁ (k) : subgrid s t k (k+1) = t := by simp [subgrid,grid_end]
  have hw : Tendsto (fun k => √(accuracy k) ^ 2) atTop (𝓝 0) := by
    simpa using accuracy_zero.sqrt.pow 2
  have ha := Subseq.finite Finset.univ (fun i =>
    (hp i).limit T (hd i) hm hw h₀ h₁)
  have hg (k) :
      MemLp (fun w => ∑ i, testSum T (Z i) (M i) (subgrid s t k) (k+1) w) 2 (law e) ∧
      second (law e) (fun w => ∑ i, testSum T (Z i) (M i) (subgrid s t k) (k+1) w) ≤
        (t-s)*C := by
    let x := fun l i w => T.d (Z i (subgrid s t k l) w)
    have hu (l) (hl : l < k+1) : subgrid s t k l ∈ Icc (0:ℝ) 1 :=
      ⟨(hm k).nonnegative l,((hm k).intervals l hl).1.le⟩
    have hb' := h.sum (hm k) (x := x)
      (fun l hl i => (slope_cont T).comp_stronglyMeasurable
        ((hp i).adapted (hu l hl).1 (hu l hl).2))
      (fun l hl i => hb i _ (hu l hl))
    have he : (fun w => ∑ i, testSum T (Z i) (M i) (subgrid s t k) (k+1) w) =
        sampleSum S (subgrid s t k) (k+1) x := by
      ext w
      simp only [testSum,pathSum,sampleSum,Finset.sum_apply,Pi.mul_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l hl => Finset.sum_congr rfl fun i _ => ?_
      rw [← hi i ((hm k).nonnegative l) ((hm k).order l)
        ((hm k).end_le (Finset.mem_range.mp hl))]
      rfl
    rw [he]
    rwa [h₀,h₁] at hb'
  exact ha.bound (fun k => (hg k).1) (fun k => (hg k).2)

end RegularCapacity.GaussianPath
end

/-!
# The empirical equations for the actual coordinates and row margins
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open ProbabilityTheory Obstruction Matrix Spectral
open scoped Real
universe u
variable (e : Experiment.{u}) {s t : ℝ}
open Step
variable {R B : ℝ}
open Columns Ito
variable (T : Test) {D : ℝ}

def colVol (j : Fin e.cols) := vol e (U e j)
def rowVol (i : Fin e.rows) := vol e (rowKernel e i)

theorem col_process (j : Fin e.cols) : Process (law e) (info e)
    (X e j) (X e j) 0 (colVol e j) := by
  refine ⟨fun {_} _ _ => (adapted e _ _).stronglyMeasurable,?_,⟨_,col_characteristics e j⟩⟩
  intro w
  exact ⟨(continuous e w j).continuousOn,(continuous e w j).continuousOn,
    integrable_zero _ _ _,col_time e j w,fun u => vol_nonneg e _ u w,
    fun _ _ _ => by simp⟩

theorem row_process (i : Fin e.rows) : Process (law e) (info e)
    (rowValue e i) (rowMartingale e i 0) (velocity e i) (rowVol e i) := by
  refine ⟨fun {_} _ _ => rowValue_known e i _,?_,row_characteristics e i⟩
  intro w
  refine ⟨(row_cont e i w).continuousOn,rowM_cont e i w,velocity_int e i w,
    row_time e i w,fun u => vol_nonneg e _ u w,?_⟩
  intro u v hs ht hr
  have hv := congrFun (rowM_diff e i hs ht hr) w
  rw [Pi.sub_apply] at hv
  rw [hv]
  exact (sub_add_cancel (rowValue e i v w-rowValue e i u w) (rowDrift e i u v w)).symm

def colDefect (s t : ℝ) := e.n⁻¹ • discrepancy T (X e) 0 (colVol e) s t
def rowDefect (s t : ℝ) := e.m⁻¹ • discrepancy T (rowValue e) (velocity e) (rowVol e) s t

theorem col_ito (hb : ∀ x ∈ Icc (-1:ℝ) 1, ‖T.d x‖ ≤ B)
    (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1) :
    MemLp (colDefect e T s t) 2 (law e) ∧
    second (law e) (colDefect e T s t) ≤ (t-s)*columnRate e B/e.n^2 := by
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (T.continuous.continuousOn (s := Icc (-1:ℝ) 1))
  have hx (j u w) : X e j u w ∈ Icc (-1:ℝ) 1 := abs_le.mp
    (by simpa only [Real.norm_eq_abs,X] using bounded e u w j)
  obtain ⟨hi,hv⟩ := (column_tested e B).defects T (col_process e)
    (fun _ {_ _} _ _ _ => rfl) (fun j u _ w => hb _ (hx j u w))
    (fun j u _ w => hD _ (hx j u w)) hs ht hr
  rw [colDefect,second_scaling,inv_pow,div_eq_mul_inv,mul_comm ((t-s)*_)]
  exact ⟨hi.const_smul _,mul_le_mul_of_nonneg_left hv (by positivity)⟩

theorem row_ito (hb : ∀ x, ‖T.d x‖ ≤ B) (hd : ∀ x, ‖T.dd x‖ ≤ D)
    (hR : 1 ≤ R) (hm : e.m ≤ R*e.n) (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1) :
    MemLp (rowDefect e T s t) 2 (law e) ∧
    second (law e) (rowDefect e T s t) ≤ (t-s)*rowRate e R B/e.m^2 := by
  obtain ⟨hi,hv⟩ := (row_tested e B hR hm).defects T (row_process e)
    (fun i => rowM_diff e i) (fun _ _ _ _ => hb _) (fun _ _ _ _ => hd _) hs ht hr
  rw [rowDefect,second_scaling,inv_pow,div_eq_mul_inv,mul_comm ((t-s)*_)]
  exact ⟨hi.const_smul _,mul_le_mul_of_nonneg_left hv (by positivity)⟩

end RegularCapacity.GaussianPath
end

/-!
# Vanishing empirical errors at arbitrary deterministic times in the sublinear regime
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open ProbabilityTheory Obstruction Matrix Spectral
open scoped Real
universe u
variable {a : ℝ} {E : ℕ → Experiment.{u}} {s t : ℕ → ℝ}
open Step
variable {R B : ℝ}
open Columns Ito
variable (T : Test) {D : ℝ}

theorem columns_weak (hr : Regime Gaussian.design a E)
    (hs : ∀ i, 0 ≤ s i) (ht : ∀ i, s i ≤ t i) (hu : ∀ i, t i ≤ 1) :
    Tendsto (fun i => second (law (E i)) (colDefect (E i) T (s i) (t i))) atTop (𝓝 0) := by
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((slope_cont T).continuousOn (s := Icc (-1:ℝ) 1))
  refine squeeze_zero (fun _ => second_nonneg _) (fun i => ?_) (column_rate_zero B hr)
  refine (col_ito (E i) T hB (hs i) (ht i) (hu i)).2.trans ?_
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (column_tested (E i) B).nonneg
    ((sub_le_self _ (hs i)).trans (hu i))) (sq_nonneg _)

theorem rows_weak (ha : 0 < a) (hr : Regime Gaussian.design a E)
    (hb : ∀ x, ‖T.d x‖ ≤ B) (hd : ∀ x, ‖T.dd x‖ ≤ D)
    (hs : ∀ i, 0 ≤ s i) (ht : ∀ i, s i ≤ t i) (hu : ∀ i, t i ≤ 1) :
    Tendsto (fun i => second (law (E i)) (rowDefect (E i) T (s i) (t i))) atTop (𝓝 0) := by
  let R := max 1 (a+1)
  have hi : a < R := (lt_add_one a).trans_le (le_max_right _ _)
  refine squeeze_zero' (.of_forall fun _ => second_nonneg _) ?_ (row_rate_zero R B ha hr)
  filter_upwards [hr.aspect.eventually (gt_mem_nhds hi)] with i hv
  have hm := (div_le_iff₀ (E i).n_pos).mp hv.le
  refine (row_ito (E i) T hb hd (le_max_left _ _) hm (hs i) (ht i) (hu i)).2.trans ?_
  have hn := (row_tested (E i) B (le_max_left _ _) hm).nonneg
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left hn
    ((sub_le_self _ (hs i)).trans (hu i))) (sq_nonneg _)

end RegularCapacity.GaussianPath
end
