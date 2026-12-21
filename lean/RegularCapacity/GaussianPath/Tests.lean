import RegularCapacity.GaussianPath.Operator

/-!
# Square bounds for arbitrary bounded predictable tests on every deterministic mesh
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
variable {K H : ℝ → Index e → Sample e → ℝ} {τ : ℕ → ℝ} {n : ℕ} {δ : ℝ}
variable {Z : Sample e → ℝ}
variable {ι : Type*} [Fintype ι] {B C : ℝ} {M : ι → ℝ → ℝ → Sample e → ℝ}

/-- Each family is tested with the same past-dependent vector across an interval. -/
structure Tested (e : Experiment.{u}) (M : ι → ℝ → ℝ → Sample e → ℝ) (B C : ℝ) : Prop where
  nonneg : 0 ≤ C
  two : ∀ i {s t}, 0 ≤ s → s ≤ t → t ≤ 1 → s < 1 → MemLp (M i s t) 2 (law e)
  known : ∀ i {s t}, 0 ≤ s → s ≤ t → t ≤ 1 → s < 1 →
    StronglyMeasurable[info e t] (M i s t)
  center : ∀ i {s t}, 0 ≤ s → s ≤ t → t ≤ 1 → s < 1 →
    (law e)[M i s t | info e s] =ᵐ[law e] 0
  price : ∀ {s t}, 0 ≤ s → s ≤ t → t ≤ 1 → s < 1 →
    ∀ (x : ι → Sample e → ℝ), (∀ i, StronglyMeasurable[info e s] (x i)) →
      (∀ i w, ‖x i w‖ ≤ B) → second (law e) (∑ i, x i * M i s t) ≤ (t-s)*C

def sampleSum (M : ι → ℝ → ℝ → Sample e → ℝ)
    (τ : ℕ → ℝ) (n : ℕ) (x : ℕ → ι → Sample e → ℝ) :=
  ∑ k ∈ Finset.range n, ∑ i, x k i * M i (τ k) (τ (k+1))

theorem Tested.sum (h : Tested e M B C) (hm : Mesh τ n δ)
    {x : ℕ → ι → Sample e → ℝ}
    (hx : ∀ k < n, ∀ i, StronglyMeasurable[info e (τ k)] (x k i))
    (hb : ∀ k < n, ∀ i w, ‖x k i w‖ ≤ B) :
    MemLp (sampleSum M τ n x) 2 (law e) ∧ second (law e) (sampleSum M τ n x) ≤ (τ n-τ 0)*C := by
  let F (k : ℕ) (i : ι) := x k i * M i (τ k) (τ (k+1))
  have hi (k) (hk : k < n) (i : ι) : MemLp (F k i) 2 (law e) :=
    (weight_top (hx k hk i) (hb k hk i)).mul
      (h.two i (hm.nonnegative k) (hm.order k) (hm.end_le hk) (hm.intervals k hk).1)
  have hg (k) (hk : k < n) : MemLp (∑ i, F k i) 2 (law e) :=
    memLp_finsetSum' _ fun i _ => hi k hk i
  have hp (k) (hk : k < n) (l) (hl : l < k) :
      pair (law e) (∑ i, F l i) (∑ i, F k i) = 0 := by
    have ht := hl.trans hk
    have hm' := hm.mono (Nat.succ_le_of_lt hl)
    refine Step.orthogonal (info_le e (τ k)) ?_ (hg l ht) (hg k hk) ?_
    · refine (Finset.stronglyMeasurable_sum _ fun i _ => ?_).mono (info_mono e hm')
      exact ((hx l ht i).mono (info_mono e (hm.order l))).mul
        (h.known i (hm.nonnegative l) (hm.order l) (hm.end_le ht) (hm.intervals l ht).1)
    · refine sums_zero (fun i _ => (hi k hk i).integrable one_le_two) ?_
      intro i _
      exact times_zero (hx k hk i) ((h.two i (hm.nonnegative k) (hm.order k) (hm.end_le hk)
        (hm.intervals k hk).1).integrable one_le_two) ((hi k hk i).integrable one_le_two)
        (h.center i (hm.nonnegative k) (hm.order k) (hm.end_le hk) (hm.intervals k hk).1)
  refine ⟨memLp_finsetSum' _ fun k hk => hg k (Finset.mem_range.mp hk),?_⟩
  change second (law e) (∑ k ∈ Finset.range n, ∑ i, F k i) ≤ _
  rw [serial hg hp]
  have hh (k) (hk : k ∈ Finset.range n) := h.price (hm.nonnegative k) (hm.order k)
    (hm.end_le (Finset.mem_range.mp hk)) (hm.intervals k (Finset.mem_range.mp hk)).1
    (x k) (hx k (Finset.mem_range.mp hk)) (hb k (Finset.mem_range.mp hk))
  refine (Finset.sum_le_sum hh).trans ?_
  rw [← Finset.sum_mul,Finset.sum_range_sub τ]

end RegularCapacity.GaussianPath
end

/-!
# Dimension-free bounds on empirical averages of the martingale terms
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

def colStep (j : Fin e.cols) (s t : ℝ) := X e j t - X e j s

theorem column_tested (B : ℝ) : Tested e (colStep e) B (columnRate e B) := by
  refine ⟨mul_nonneg (sq_nonneg _) (mul_nonneg e.n_pos.le (sq_nonneg _)),
    fun j {u v} _ _ _ _ => (X_l2 e j v).sub (X_l2 e j u),?_,?_,?_⟩
  · intro j u v _ ht _ _
    exact (adapted e v j).stronglyMeasurable.sub
      ((adapted e u j).stronglyMeasurable.mono (info_mono e ht))
  · intro j u v hs ht hr hu
    have hi := (X_l2 e j u).integrable one_le_two
    exact minus_zero ((X_l2 e j v).integrable one_le_two) hi
      (show (law e)[X e j v | info e u] =ᵐ[law e] X e j u from
        tower e ⟨hs,hu.le⟩ ⟨hs.trans ht,hr⟩ ht j)
      (EventuallyEq.of_eq (condExp_of_stronglyMeasurable (info_le e u)
        (adapted e u j).stronglyMeasurable hi))
  exact fun hs ht hr hu _ hx hb => column_weighted e hs ht hr hu hx hb

theorem row_tested (B : ℝ) (hR : 1 ≤ R) (hm : e.m ≤ R*e.n) :
    Tested e (rowMartingale e) B (rowRate e R B) := by
  have := cut_pos hR
  have := e.m_pos
  have := tailSum_pos
  exact ⟨by unfold rowRate; positivity,fun i {u _} _ _ hr _ => row_l2 e i u hr,
    fun i {_ _} _ ht hr _ => rowMartingale_known e i ht hr,
    fun i {_ _} hs ht hr _ => row_zero e i hs ht hr,
    fun hs ht hr hu _ hx hb => row_weighted e hs ht hr hu hR hm hx hb⟩

variable {a : ℝ} {E : ℕ → Experiment.{u}}

theorem column_rate_zero (B : ℝ) (hr : Regime Gaussian.design a E) :
    Tendsto (fun i => columnRate (E i) B / (E i).n^2) atTop (𝓝 0) := by
  have hi := (sublinear hr).mul_const (B^2)
  rw [zero_mul] at hi
  refine hi.congr fun i => ?_
  have := (E i).n_pos
  unfold columnRate
  field_simp

theorem row_rate_zero (R B : ℝ) (ha : 0 < a) (hr : Regime Gaussian.design a E) :
    Tendsto (fun i => rowRate (E i) R B / (E i).m^2) atTop (𝓝 0) := by
  have hv := ((sublinear hr).mul_const (cut R)).add (tendsto_inv_atTop_zero.comp hr.grows)
  have hi := ((hv.div hr.aspect ha.ne').mul_const (B^2+1)).mul_const (2*tailSum)
  simp only [zero_mul,add_zero,zero_div] at hi
  refine hi.congr fun i => ?_
  have := (E i).n_pos
  have := (E i).m_pos
  simp only [Function.comp_apply,Pi.div_apply,Experiment.aspect,rowRate]
  field_simp

end RegularCapacity.GaussianPath
end

/-!
# Vanishing empirical stochastic sums without interchanging mesh and dimension limits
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
variable {K H : ℝ → Index e → Sample e → ℝ} {τ : ℕ → ℝ} {n : ℕ} {δ : ℝ}
variable {Z : Sample e → ℝ}
variable {ι : Type*} [Fintype ι] {B C : ℝ} {M : ι → ℝ → ℝ → Sample e → ℝ}

def averageSum (M : ι → ℝ → ℝ → Sample e → ℝ) (N : ℝ)
    (τ : ℕ → ℝ) (n : ℕ) (x : ℕ → ι → Sample e → ℝ) := N⁻¹ • sampleSum M τ n x

theorem Tested.average (h : Tested e M B C) (hm : Mesh τ n δ) (N : ℝ)
    {x : ℕ → ι → Sample e → ℝ}
    (hx : ∀ k < n, ∀ i, StronglyMeasurable[info e (τ k)] (x k i))
    (hb : ∀ k < n, ∀ i w, ‖x k i w‖ ≤ B) :
    MemLp (averageSum M N τ n x) 2 (law e) ∧ second (law e) (averageSum M N τ n x) ≤ C/N^2 := by
  obtain ⟨hi,hv⟩ := h.sum hm hx hb
  have hh := hv.trans (mul_le_of_le_one_left h.nonneg ((sub_le_self _ hm.first).trans hm.last))
  rw [averageSum,second_scaling,inv_pow,div_eq_mul_inv,mul_comm C]
  exact ⟨hi.const_smul _,mul_le_mul_of_nonneg_left hh (by positivity)⟩

variable {a : ℝ} {E : ℕ → Experiment.{u}}
variable {clock : ℕ → ℕ → ℝ} {count : ℕ → ℕ} {width : ℕ → ℝ}

theorem columns_zero (hr : Regime Gaussian.design a E)
    (hm : ∀ i, Mesh (clock i) (count i) (width i))
    {x : ∀ i, ℕ → Fin (E i).cols → Sample (E i) → ℝ}
    (hx : ∀ i k, k < count i → ∀ j, StronglyMeasurable[info (E i) (clock i k)] (x i k j))
    (hb : ∀ i k, k < count i → ∀ j w, ‖x i k j w‖ ≤ B) :
    Tendsto (fun i => second (law (E i))
      (averageSum (colStep (E i)) (E i).n (clock i) (count i) (x i))) atTop (𝓝 0) :=
  squeeze_zero (fun _ => second_nonneg _) (fun i =>
    ((column_tested (E i) B).average (hm i) (E i).n (hx i) (hb i)).2) (column_rate_zero B hr)

theorem rows_zero (ha : 0 < a) (hr : Regime Gaussian.design a E)
    (hm : ∀ i, Mesh (clock i) (count i) (width i))
    {x : ∀ i, ℕ → Fin (E i).rows → Sample (E i) → ℝ}
    (hx : ∀ i k, k < count i → ∀ j, StronglyMeasurable[info (E i) (clock i k)] (x i k j))
    (hb : ∀ i k, k < count i → ∀ j w, ‖x i k j w‖ ≤ B) :
    Tendsto (fun i => second (law (E i))
      (averageSum (rowMartingale (E i)) (E i).m (clock i) (count i) (x i))) atTop (𝓝 0) := by
  let R := max 1 (a+1)
  have hi : a < R := (lt_add_one a).trans_le (le_max_right _ _)
  refine squeeze_zero' (.of_forall fun _ => second_nonneg _) ?_ (row_rate_zero R B ha hr)
  filter_upwards [hr.aspect.eventually (gt_mem_nhds hi)] with i hv
  have hu := (div_le_iff₀ (E i).n_pos).mp hv.le
  exact ((row_tested (E i) B (le_max_left _ _) hu).average (hm i) (E i).m (hx i) (hb i)).2

end RegularCapacity.GaussianPath
end
