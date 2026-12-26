import RegularCapacity.GaussianPath.Coordinate

/-!
# Summing coordinate oscillations on arbitrary deterministic partitions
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
open Tensor (gaussian)
open Canonical (observations)
variable {u : ℝ} {W : Sample e → ℝ}
variable {τ : ℕ → ℝ} {n : ℕ}

def rowHeight (i : Fin e.rows) (t : ℝ) := second (law e) (rowMartingale e i 0 t)

theorem noise_delta (i : Fin e.rows) (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1) :
    second (law e) (rowMartingale e i s t) = rowHeight e i t-rowHeight e i s := by
  have hz := Step.orthogonal (info_le e s) (rowMartingale_known e i hs (ht.trans hr))
    (row_l2 e i 0 (ht.trans hr)) (row_l2 e i s hr) (row_zero e i hs ht hr)
  rw [rowHeight,rowHeight,← row_add e i hs ht hr,
    plus (row_l2 e i 0 (ht.trans hr)) (row_l2 e i s hr),hz]
  ring

def colTotal (τ : ℕ → ℝ) (n : ℕ) (w : Sample e) :=
  ∑ k ∈ Finset.range n, ∑ j, columnSwing e j (τ k) (τ (k+1)) w ^ 2

def noiseTotal (τ : ℕ → ℝ) (n : ℕ) (w : Sample e) :=
  ∑ k ∈ Finset.range n, ∑ i, noiseSwing e i (τ k) (τ (k+1)) w ^ 2

def sweep (τ : ℕ → ℝ) (n : ℕ) (w : Sample e) :=
  (colTotal e τ n w + noiseTotal e τ n w + colMass e 0 1 w)/e.n

structure Partition (τ : ℕ → ℝ) (n : ℕ) : Prop where
  start : τ 0 = 0
  last : τ n = 1
  mono : Monotone τ

theorem Partition.bounds (h : Partition τ n) {k : ℕ} (hk : k < n) :
    0 ≤ τ k ∧ τ k ≤ τ (k+1) ∧ τ (k+1) ≤ 1 :=
  ⟨h.start.ge.trans (h.mono (Nat.zero_le _)),h.mono (Nat.le_succ k),
    (h.mono (Nat.succ_le_of_lt hk)).trans h.last.le⟩

theorem col_total (h : Partition τ n) :
    Integrable (colTotal e τ n) (law e) ∧ ∫ w, colTotal e τ n w ∂law e ≤ 4*e.n := by
  have hh (k) (hk : k ∈ Finset.range n) (j : Fin e.cols) :=
    let b := h.bounds (Finset.mem_range.mp hk)
    col_swing e j b.1 b.2.1 b.2.2
  have hi (k) (hk : k ∈ Finset.range n) (j) (_ : j ∈ Finset.univ) :=
    (hh k hk j).1.integrable_sq
  have hv (k) (hk : k ∈ Finset.range n) := integrable_finsetSum _ (hi k hk)
  refine ⟨integrable_finsetSum _ hv,?_⟩
  unfold colTotal
  rw [integral_finsetSum _ hv]
  have hh' (k) (hk : k ∈ Finset.range n) :
      (∫ w, ∑ j, columnSwing e j (τ k) (τ (k+1)) w ^ 2 ∂law e) ≤
        ∑ j, 4*(height e j (τ (k+1))-height e j (τ k)) := by
    rw [integral_finsetSum _ (hi k hk)]
    exact Finset.sum_le_sum fun j _ => (hh k hk j).2
  refine (Finset.sum_le_sum hh').trans ?_
  rw [Finset.sum_comm]
  have hb (j : Fin e.cols) (_ : j ∈ Finset.univ) :
      (∑ k ∈ Finset.range n, 4*(height e j (τ (k+1))-height e j (τ k))) ≤ 4 := by
    rw [← Finset.mul_sum,Finset.sum_range_sub (fun k => height e j (τ k)),h.start,h.last]
    have hu : height e j 1 ≤ 1 := by
      refine (integral_mono (X_l2 e j 1).integrable_sq (integrable_const _) (fun w => ?_)).trans
        (by simp : (∫ _ : Sample e, (1:ℝ) ∂law e) ≤ 1)
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) (bounded e 1 w j) 2).trans (by norm_num)
    linarith only [hu,show 0 ≤ height e j 0 from second_nonneg (μ := law e) (X e j 0)]
  exact (Finset.sum_le_sum hb).trans (by rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,e.card_n,mul_comm])

end RegularCapacity.GaussianPath
end

/-!
# One positive random variable controls the two sums of oscillations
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
open Tensor (gaussian)
open Canonical (observations)
variable {u : ℝ} {W : Sample e → ℝ}
variable {τ : ℕ → ℝ} {n : ℕ}

theorem noise_total (hR : 1 ≤ R) (hm : e.m ≤ R*e.n) (h : Partition τ n) :
    Integrable (noiseTotal e τ n) (law e) ∧
    ∫ w, noiseTotal e τ n w ∂law e ≤ 4*(terminalFactor R * e.n) := by
  have hh (k) (hk : k ∈ Finset.range n) (i : Fin e.rows) :=
    let b := h.bounds (Finset.mem_range.mp hk)
    noise_swing e i b.1 b.2.1 b.2.2
  have hi (k) (hk : k ∈ Finset.range n) (i) (_ : i ∈ Finset.univ) :=
    (hh k hk i).1.integrable_sq
  have hv (k) (hk : k ∈ Finset.range n) := integrable_finsetSum _ (hi k hk)
  refine ⟨integrable_finsetSum _ hv,?_⟩
  unfold noiseTotal
  rw [integral_finsetSum _ hv]
  have hh' (k) (hk : k ∈ Finset.range n) :
      (∫ w, ∑ i, noiseSwing e i (τ k) (τ (k+1)) w ^ 2 ∂law e) ≤
        ∑ i, 4*(rowHeight e i (τ (k+1))-rowHeight e i (τ k)) := by
    rw [integral_finsetSum _ (hi k hk)]
    obtain ⟨hs,ht,hr⟩ := h.bounds (Finset.mem_range.mp hk)
    exact Finset.sum_le_sum fun i _ => by rw [← noise_delta e i hs ht hr]; exact (hh k hk i).2
  refine (Finset.sum_le_sum hh').trans ?_
  rw [Finset.sum_comm]
  have hb (i : Fin e.rows) (_ : i ∈ Finset.univ) :
      (∑ k ∈ Finset.range n, 4*(rowHeight e i (τ (k+1))-rowHeight e i (τ k))) ≤
        4*second (law e) (rowMartingale e i 0 1) := by
    rw [← Finset.mul_sum,Finset.sum_range_sub (fun k => rowHeight e i (τ k)),h.start,h.last]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (second_nonneg _)) (by norm_num)
  refine (Finset.sum_le_sum hb).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (noise_terminal e hR hm) (by norm_num)

def sweepFactor (R : ℝ) := 5+4*terminalFactor R

theorem sweep_pos (τ : ℕ → ℝ) (n : ℕ) (w : Sample e) : 0 ≤ sweep e τ n w :=
  div_nonneg (add_nonneg (add_nonneg
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
    (mass_pos _ _ _ _)) e.n_pos.le

theorem sweep_mean (hR : 1 ≤ R) (hm : e.m ≤ R*e.n) (h : Partition τ n) :
    Integrable (sweep e τ n) (law e) ∧
    ∫ w, sweep e τ n w ∂law e ≤ sweepFactor R := by
  obtain ⟨hc,hc'⟩ := col_total e h
  obtain ⟨hn,hn'⟩ := noise_total e hR hm h
  have hi := mass_int e (le_refl 0) (le_refl 1)
  refine ⟨((hc.add hn).add hi).div_const _,?_⟩
  change (∫ w, ((colTotal e τ n + noiseTotal e τ n) w + colMass e 0 1 w)/e.n ∂law e) ≤ _
  rw [integral_div,integral_add (hc.add hn) hi,integral_add' hc hn,div_le_iff₀ e.n_pos,sweepFactor]
  linarith only [hc',hn',mass_le e le_rfl zero_le_one le_rfl]

theorem sweep_risk (hR : 1 ≤ R) (hm : e.m ≤ R*e.n) (h : Partition τ n) {r : ℝ}
    (hr : 0 < r) : risk (law e) (fun w => sweep e τ n w ≤ r) ≤ sweepFactor R/r := by
  obtain ⟨hi,hb⟩ := sweep_mean e hR hm h
  have hv := mul_meas_ge_le_integral_of_nonneg (.of_forall (sweep_pos e τ n)) hi r
  refine (measureReal_mono (μ := law e) (s₂ := {w | r ≤ sweep e τ n w}) ?_).trans ?_
  · exact fun w hw => (lt_of_not_ge hw).le
  rw [le_div_iff₀ hr,mul_comm]
  exact hv.trans hb

end RegularCapacity.GaussianPath
end

/-!
# A pathwise common bound for all choices of evaluation times inside a block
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
open Tensor (gaussian)
open Canonical (observations)
variable {u : ℝ} {W : Sample e → ℝ}
variable {τ : ℕ → ℝ} {n : ℕ}

def swingSq (i : Fin e.rows) (s t : ℝ) (w : Sample e) :=
  2*(noiseSwing e i s t w ^ 2 + driftCharge e i s t w)

def combined (s t : ℝ) (w : Sample e) :=
  ((∑ j, columnSwing e j s t w ^ 2) + ∑ i, swingSq e i s t w)/e.n

theorem swing_sq_nonneg (i : Fin e.rows) (s t : ℝ) (w : Sample e) :
    0 ≤ swingSq e i s t w :=
  mul_nonneg (by norm_num) (add_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _))

theorem combined_nonneg (s t : ℝ) (w : Sample e) : 0 ≤ combined e s t w :=
  div_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => swing_sq_nonneg _ _ _ _ _)) e.n_pos.le

theorem within_block (hs : 0 ≤ s) (hr : t ≤ 1)
    {v : Fin e.cols → ℝ} {r : Fin e.rows → ℝ}
    (hv : ∀ j, v j ∈ Icc s t) (hu : ∀ i, r i ∈ Icc s t) (w : Sample e) :
    ((∑ j, (X e j (v j) w-X e j s w)^2) +
      ∑ i, (rowValue e i (r i) w-rowValue e i s w)^2)/e.n ≤ combined e s t w := by
  refine div_le_div_of_nonneg_right (add_le_add (Finset.sum_le_sum fun j _ => ?_)
    (Finset.sum_le_sum fun i _ => row_move_sq e i hs (hu i) hr w)) e.n_pos.le
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (col_move e j (hv j) w) 2

theorem combined_le (h : Partition τ n) (w : Sample e) :
    (∑ k ∈ Finset.range n, combined e (τ k) (τ (k+1)) w) ≤ 2*sweep e τ n w := by
  have hmass : (∑ k ∈ Finset.range n, ∑ i, driftCharge e i (τ k) (τ (k+1)) w) ≤
      colMass e 0 1 w := by
    have hh (k) (hk : k ∈ Finset.range n) :
        (∑ i, driftCharge e i (τ k) (τ (k+1)) w) ≤
          colMass e 0 (τ (k+1)) w - colMass e 0 (τ k) w := by
      obtain ⟨hs,ht,hr⟩ := h.bounds (Finset.mem_range.mp hk)
      rw [mass_delta e hs ht hr w]
      exact drift_charge_total e hs hr w
    refine (Finset.sum_le_sum hh).trans ?_
    rw [Finset.sum_range_sub (fun k => colMass e 0 (τ k) w),h.last]
    exact sub_le_self _ (mass_pos _ _ _ _)
  simp only [combined,swingSq,sweep,← Finset.sum_div,Finset.sum_add_distrib,
    ← Finset.mul_sum,← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ e.n_pos.le
  have hz : 0 ≤ colTotal e τ n w :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold colTotal noiseTotal at *
  linarith only [hmass,hz]

end RegularCapacity.GaussianPath
end

/-!
# Deterministic physical and variance clocks on the fixed interval from zero to two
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
open Tensor (gaussian)
open Canonical (observations)

def speedTime (s : ℝ) := s + meanSize e s
def clampTime (u : ℝ) := max (speedTime e 0) (min (speedTime e 1) u)
def physical (u : ℝ) := Function.invFunOn (speedTime e) (Icc 0 1) (clampTime e u)
def varianceTime (u : ℝ) := meanSize e (physical e u)

theorem speed_strict : StrictMonoOn (speedTime e) (Icc 0 1) :=
  fun _ hs _ ht h => add_lt_add_of_lt_of_le h (mean_mono e hs ht h.le)

theorem speed_ends : speedTime e 0 ≤ speedTime e 1 :=
  (speed_strict e).monotoneOn (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) zero_le_one

theorem clamp_spec (u : ℝ) : clampTime e u ∈ Icc (speedTime e 0) (speedTime e 1) :=
  ⟨le_max_left _ _,max_le (speed_ends e) (min_le_left _ _)⟩

theorem physical_spec (u : ℝ) :
    physical e u ∈ Icc 0 1 ∧ speedTime e (physical e u) = clampTime e u :=
  Function.invFunOn_pos (intermediate_value_Icc zero_le_one
    (continuous_id.add (mean_cont e)).continuousOn (clamp_spec e u))

theorem phys_mem (u : ℝ) : physical e u ∈ Icc 0 1 := (physical_spec e u).1
theorem var_mem (u : ℝ) : varianceTime e u ∈ Icc 0 1 := mean_range e _

theorem clock_identity (u : ℝ) : physical e u + varianceTime e u = clampTime e u :=
  (physical_spec e u).2

theorem phys_speed (h : s ∈ Icc (0:ℝ) 1) : physical e (speedTime e s) = s := by
  refine (speed_strict e).injOn (phys_mem _ _) h ?_
  rw [(physical_spec e _).2,clampTime,min_eq_right
    ((speed_strict e).monotoneOn h (right_mem_Icc.mpr zero_le_one) h.2),max_eq_right
      ((speed_strict e).monotoneOn (left_mem_Icc.mpr zero_le_one) h h.1)]

theorem phys_start : physical e 0 = 0 := by
  apply (speed_strict e).injOn (phys_mem _ _) (left_mem_Icc.mpr zero_le_one)
  rw [(physical_spec e _).2,clampTime,max_eq_left]
  exact (min_le_right _ _).trans (add_nonneg le_rfl (mean_range e 0).1)

theorem phys_end : physical e 2 = 1 := by
  apply (speed_strict e).injOn (phys_mem _ _) (right_mem_Icc.mpr zero_le_one)
  have h : speedTime e 1 ≤ 2 := (add_le_add le_rfl (mean_range e 1).2).trans (by norm_num)
  rw [(physical_spec e _).2,clampTime,min_eq_left h,max_eq_right (speed_ends e)]

theorem phys_mono : Monotone (physical e) := by
  intro x y h
  rw [← (speed_strict e).le_iff_le (phys_mem e x) (phys_mem e y),
    (physical_spec e x).2,(physical_spec e y).2]
  exact max_le_max le_rfl (min_le_min le_rfl h)

theorem var_mono : Monotone (varianceTime e) :=
  fun x y h => mean_mono e (phys_mem e x) (phys_mem e y) (phys_mono e h)

theorem clamp_delta (ht : s ≤ t) : clampTime e t-clampTime e s ≤ t-s := by
  unfold clampTime
  generalize speedTime e 0 = a
  generalize speedTime e 1 = b
  simp only [max_def,min_def]
  split_ifs <;> linarith

theorem clock_delta (ht : s ≤ t) : physical e t-physical e s ≤ t-s ∧
    varianceTime e t-varianceTime e s ≤ t-s := by
  have h := clamp_delta e ht
  rw [← clock_identity,← clock_identity] at h
  constructor <;> linarith only [h,phys_mono e ht,var_mono e ht]

end RegularCapacity.GaussianPath
end

/-!
# Partitions with uniformly small physical and expected bracket increments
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
open Tensor (gaussian)
open Canonical (observations)
variable {u : ℝ} {W : Sample e → ℝ}
variable {τ : ℕ → ℝ} {n : ℕ}
variable {a : ℝ} {E : ℕ → Experiment.{u}}

theorem one_lip {f : ℝ → ℝ} (hm : Monotone f)
    (hd : ∀ {u v}, u ≤ v → f v-f u ≤ v-u) : LipschitzWith 1 f := by
  refine LipschitzWith.of_dist_le_mul ?_
  intro x y
  rw [NNReal.coe_one,one_mul]
  rcases le_total x y with h|h
  · rw [dist_comm,Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (hm h)),abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact hd h
  rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (hm h)),abs_of_nonneg (sub_nonneg.mpr h)]
  exact hd h

theorem phys_lip : LipschitzWith 1 (physical e) :=
  one_lip (phys_mono e) fun ht => (clock_delta e ht).1

theorem var_lip : LipschitzWith 1 (varianceTime e) :=
  one_lip (var_mono e) fun ht => (clock_delta e ht).2

def count (k : ℕ) : ℕ := 4^k
def meshWidth (k : ℕ) : ℝ := 2/(count k : ℝ)
def node (k j : ℕ) : ℝ := j*meshWidth k
def times (k j : ℕ) := physical e (node k j)
def swingLimit (k : ℕ) : ℝ := 2^k

theorem count_pos (k : ℕ) : 0 < count k := by unfold count; positivity
theorem width_pos (k : ℕ) : 0 < meshWidth k := by unfold meshWidth count; positivity
theorem limit_pos (k : ℕ) : 0 < swingLimit k := by unfold swingLimit; positivity

theorem node_mono (k : ℕ) : Monotone (node k) :=
  fun _ _ h => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (width_pos k).le

theorem node_zero (k : ℕ) : node k 0 = 0 := by simp [node]

theorem node_end (k : ℕ) : node k (count k) = 2 := by
  have := count_pos k
  unfold node meshWidth
  field_simp

theorem node_succ (k j : ℕ) : node k (j+1) = node k j + meshWidth k := by
  simp [node,add_mul]

theorem times_partition (k : ℕ) : Partition (times e k) (count k) :=
  ⟨by rw [times,node_zero,phys_start],by rw [times,node_end,phys_end],
    (phys_mono e).comp (node_mono k)⟩

theorem times_delta (k j : ℕ) :
    times e k (j+1)-times e k j ≤ meshWidth k ∧
    meanSize e (times e k (j+1))-meanSize e (times e k j) ≤ meshWidth k := by
  have h := clock_delta e (node_mono k (Nat.le_succ j))
  rwa [show node k (j+1)-node k j = meshWidth k by rw [node_succ,add_sub_cancel_left]] at h

theorem width_zero : Tendsto meshWidth atTop (𝓝 0) := by
  have hv := (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 4 by norm_num))
  unfold meshWidth
  simpa only [count,Nat.cast_pow,Nat.cast_ofNat] using
    (tendsto_const_nhds (x := (2:ℝ))).div_atTop hv

theorem weighted_zero : Tendsto (fun k => meshWidth k*swingLimit k) atTop (𝓝 0) := by
  have hv := (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num))
  refine ((tendsto_const_nhds (x := (2:ℝ))).div_atTop hv).congr fun k => ?_
  simp only [meshWidth,count,Nat.cast_pow,Nat.cast_ofNat,swingLimit,
    show (4:ℝ) = 2^2 by norm_num]
  field_simp
  rw [← pow_mul,mul_comm 2 k,pow_mul]

end RegularCapacity.GaussianPath
end
