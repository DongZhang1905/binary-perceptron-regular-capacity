import RegularCapacity.GaussianPath.RowPopulation

/-!
# Simultaneous margin and column laws with the two endpoint conditions
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open Obstruction LimitClock
universe u
variable {a : ℝ} {E : ℕ → Experiment.{u}}
variable {ω : ∀ i, Sample (E i)} {K : ℝ} {q : ℕ → Probe}
variable {p t : ℝ → ℝ}
open Spectral Endpoint
variable {v : ℕ → ℕ} {x : ℝ}
open Columns
variable {A : ℕ → ℕ → Law}
variable {P : Path}

structure Marginals (a : ℝ) (E : ℕ → Experiment.{u}) (ω : ∀ i, Sample (E i))
    (K : ℝ) (q : ℕ → Probe) (p t : ℝ → ℝ) (P : Path) (ν : ℝ → ProbabilityMeasure ℝ) : Prop
    extends Prepared a E ω K q p t where
  columns : ColumnPath E ω t P
  rows : ∀ x, Tendsto (margins E ω x) atTop (𝓝 (ν x))

variable {ν : ℝ → ProbabilityMeasure ℝ}

theorem Prepared.marginals (h : Prepared a E ω K q p t) (hP : ColumnPath E ω t P) :
    ∃ (r : ℕ → ℕ) (ν : ℝ → ProbabilityMeasure ℝ), StrictMono r ∧
      Marginals a (E ∘ r) (fun i => ω (r i)) K q p t P ν := by
  obtain ⟨r,M,hr,hm⟩ := h.row_nodes
  have hs := h.subseq hr.tendsto_atTop
  obtain ⟨ν,hν⟩ := hs.toSynchronized.margins_all hm
  exact ⟨r,ν,hr,hs,hP.subseq hr.tendsto_atTop,hν⟩

namespace Marginals

theorem subseq (h : Marginals a E ω K q p t P ν) {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) :
    Marginals a (E ∘ r) (fun i => ω (r i)) K q p t P ν :=
  ⟨h.toPrepared.subseq hr,h.columns.subseq hr,fun x => (h.rows x).comp hr⟩

variable (h : Marginals a E ω K q p t P ν)
include h

theorem second (x : ℝ) : MemLp id 2 (ν x : Measure ℝ) ∧
    (∫ y, y^2 ∂(ν x : Measure ℝ)) ≤ K/(a/2) :=
  limit_square (div_nonneg h.bound (half_pos h.positive).le) (h.rows x)
    (fun _ => rowPop_int _ _ _ (continuous_id.pow 2)) (h.square_bound x)

theorem state (x : ℝ) {f : ℝ → ℝ} (hf : Continuous f) (hk : HasCompactSupport f) :
    Tendsto (stateAt E ω x f) atTop (𝓝 (a * ∫ y, f y ∂(ν x : Measure ℝ))) :=
  margins_mean h.toSelected (h.rows x) hf (hk.exists_bound_of_continuous hf)

theorem read (hv : Covers v x) {f : ℝ → ℝ} (hf : Continuous f) (hk : HasCompactSupport f) :
    Tendsto (readRow E ω v f) refineLimit (𝓝 (a * ∫ y, f y ∂(ν x : Measure ℝ))) := by
  have hd := h.compare_row hv (compact_modulus hf hk)
  simpa only [sub_sub_cancel,sub_zero] using (lift_dimension.2 (h.state x hf hk)).sub hd

theorem start : (ν 0 : Measure ℝ) = Measure.dirac 0 := by
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  rw [integral_dirac]
  have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 (h.rows 0)
    (.ofNormedAddCommGroup f f.continuous _
      (f.hasCompactSupport.exists_bound_of_continuous f.continuous).choose_spec)
  refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
  filter_upwards [h.design 0] with i hi
  change f 0 = ∫ y, f y ∂counting
    (fun j => rowValue (E i) j (physical (E i) 0) (ω i)) (E i).m
  rw [counting_eval (E i).m_pos _ (f := ⇑f) f.continuous]
  simp only [phys_start,rowValue,hi.1,Matrix.zero_mulVec,Pi.zero_apply,avg_const,
    Experiment.card_m,div_self (E i).m_pos.ne',one_mul]

theorem terminal : ∀ᵐ y ∂(ν 2 : Measure ℝ), 0 ≤ y := by
  let f := fun y : ℝ => min (1:ℝ) (Endpoint.negative y)
  have hc : Continuous f := continuous_const.min (continuous_const.max continuous_id.neg)
  have hn (y) : 0 ≤ f y := le_min zero_le_one (le_max_left _ _)
  let F := BoundedContinuousFunction.ofNormedAddCommGroup f hc 1
    (fun y => by rw [Real.norm_eq_abs,abs_of_nonneg (hn y)]; exact min_le_left _ _)
  have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 (h.rows 2) F
  have he : (∫ y, f y ∂(ν 2 : Measure ℝ)) = 0 := by
    refine tendsto_nhds_unique ht (squeeze_zero (fun _ => integral_nonneg hn) ?_ h.deficit)
    intro i
    change (∫ y, f y ∂counting
      (fun j => rowValue (E i) j (physical (E i) 2) (ω i)) (E i).m) ≤ _
    rw [counting_eval (E i).m_pos _ hc,phys_end]
    exact avg_mono (E i).m_pos.le fun j => min_le_right _ _
  filter_upwards [(integral_eq_zero_iff_of_nonneg hn (F.integrable _)).mp he] with y hy
  change min (1:ℝ) (max 0 (-y)) = 0 at hy
  exact le_of_not_gt fun hy' => (lt_min zero_lt_one (lt_max_of_lt_right (neg_pos.mpr hy'))).ne' hy

end Marginals

end RegularCapacity.GaussianPath
end

/-!
# Uniform control of the Brownian design near physical time zero
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open Obstruction LimitClock
universe u
variable {a : ℝ} {E : ℕ → Experiment.{u}}
variable {ω : ∀ i, Sample (E i)} {K : ℝ} {q : ℕ → Probe}
variable {p t : ℝ → ℝ}
open Spectral Endpoint
variable {v : ℕ → ℕ} {x : ℝ}
open Matrix
open scoped Real
open ProbabilityTheory Remaining

def Origin (E : ℕ → Experiment.{u}) (ω : ∀ i, Sample (E i)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in atTop, ∀ s ∈ Icc (0:ℝ) δ,
    Bound (Y (E i) s (ω i)) ε

theorem Origin.subseq (h : Origin E ω) {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) :
    Origin (E ∘ r) (fun i => ω (r i)) := by
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := h ε hε
  exact ⟨δ,hδ,hr.eventually hd⟩

theorem origin_events (hr : Regime Gaussian.design a E) :
    ∃ G, HighProbability (fun i => law (E i)) G ∧
      ∀ ω : ∀ i, Sample (E i), (∀ᶠ i in atTop, ω i ∈ G i) → Origin E ω := by
  obtain ⟨K,hK,G,hG,he⟩ := cap_events hr
  have hh : Tendsto (fun i => endRisk (E i) K) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ => risk_nonneg) ?_ hG.2
    filter_upwards [he] with i hi
    exact measureReal_mono fun w hw hg => hw (hi w hg)
  let D := fun k i (w : Sample (E i)) => ∀ s ∈ Icc (0:ℝ) (min (meshWidth k) 1),
    Bound (Y (E i) s w) (meshWidth k*K)
  have hd (k) : Tendsto (fun i => risk (law (E i)) (D k i)) atTop (𝓝 0) := by
    have ht := hh.const_mul 2
    rw [mul_zero] at ht
    refine squeeze_zero (fun _ => risk_nonneg) (fun i => ?_) ht
    have hb : BrownianInputs (law (E i)) (Y (E i)) :=
      Motion.motion Canonical.observations (E i).n
    have hz : risk (law (E i)) (fun w => Y (E i) 0 w = 0) ≤ 0 :=
      ((measureReal_eq_zero_iff (measure_ne_top _ _)).mpr (ae_iff.mp (starts_zero (E i)))).le
    have hv := hb.maximal (d := meshWidth k) (le_refl 0) (le_min (width_pos k).le zero_le_one)
      (min_le_right _ _) hK (by rw [sub_zero]; exact min_le_left (meshWidth k) _)
    have hi : risk (law (E i)) (fun w => Bound (normalized (Y (E i)) 1 w) K) =
        endRisk (E i) K := by simp [endRisk,normalized]
    rw [hi] at hv
    refine (risk_transfer (Q := D k i) (risk_and hz hv) ?_).trans (zero_add _).le
    rintro w ⟨h₀,h₁⟩ s hs
    simpa only [h₀,sub_zero] using h₁ s hs
  obtain ⟨A,hA,ha⟩ := diagonal_events hd
  refine ⟨A,hA,fun ω hω ε hε => ?_⟩
  have ht := width_zero.mul_const K
  rw [zero_mul] at ht
  obtain ⟨k,hk⟩ := (ht.eventually_lt_const hε).exists
  refine ⟨_,lt_min (width_pos k) zero_lt_one,?_⟩
  filter_upwards [hω,ha k] with i hi he'
  exact fun _ hs => (he' _ hi _ hs).mono hk.le

end RegularCapacity.GaussianPath
end

/-!
# A common sequence for all the state, test, spectral and origin events
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open Obstruction LimitClock
universe u
variable {a : ℝ} {E : ℕ → Experiment.{u}}
variable {ω : ∀ i, Sample (E i)} {K : ℝ} {q : ℕ → Probe}
variable {p t : ℝ → ℝ}
open Spectral Endpoint
variable {v : ℕ → ℕ} {x : ℝ}
open Columns
variable {A : ℕ → ℕ → Law}
variable {P : Path}
open ProbabilityTheory Remaining

theorem origin_selection (ha : 0 < a) (hr : Regime Gaussian.design a E)
    (hc : Small (fun i => (E i).μ) (fun i => (E i).clippedCost)) (q : ℕ → Probe) :
    ∃ (ω : ∀ i, Sample (E i)) (K : ℝ), Selected a E ω K q ∧ Stable E ω ∧ Origin E ω := by
  obtain ⟨K,hK,hm⟩ := matrix_zero hr
  choose G hG hg using fun k => (col_small hr (q k)).events
  choose H hH hh using fun k => (row_small ha hr (q k)).events
  let D := fun k i w => clocksGood (E i) k w ∧ matrixGood (E i) K k w ∧ w ∈ G k i ∩ H k i
  have hd : ∀ k, Tendsto (fun i => risk (law (E i)) (D k i)) atTop (𝓝 0) := by
    intro k
    have hi := (clocks_zero hr k).add ((hm k).add (intersection (hG k) (hH k)).2)
    rw [add_zero,add_zero] at hi
    exact squeeze_zero (fun _ => risk_nonneg)
      (fun i => risk_and le_rfl (risk_and le_rfl le_rfl)) hi
  obtain ⟨U,hU,hu⟩ := origin_events hr
  obtain ⟨F,hF,hj⟩ := path_joint_events hr
  obtain ⟨A,hA,ht⟩ := terminal_events ha hr hc
  obtain ⟨B,hB,hb⟩ := diagonal_events hd
  obtain ⟨C,_,hC,hc'⟩ := mesh_events (swings_summable (max 1 (a+1))) (swings_risk hr)
    (ε := 1/2) (by norm_num)
  obtain ⟨ω,hw⟩ := choose_positive (E := C) (μ := fun i => law (E i))
    (by norm_num : (0:ℝ) < 1-1/2) (.of_forall hC)
    (intersection (intersection hF hU) (intersection hA hB))
  have hD (k) : ∀ᶠ i in atTop, D k i (ω i) := by
    filter_upwards [hw,hb k] with i hi he
    exact he _ hi.1.2.2
  obtain ⟨hs,hv⟩ := ht ω (hw.mono fun _ h => h.1.2.1)
  refine ⟨ω,K,⟨ha,hr,hK,?_,fun k => (hD k).mono fun _ h => h.1,
    fun k => (hD k).mono fun _ h => h.2.1,
    fun k => hg k ω ((hD k).mono fun _ h => h.2.2.1),
    fun k => hh k ω ((hD k).mono fun _ h => h.2.2.2),vanishes hr ω,hs,hv⟩,
    fun r ht' => hj r ht' _ (ht'.eventually (hw.mono fun _ h => h.1.1.1)),
    hu ω (hw.mono fun _ h => h.1.1.2)⟩
  filter_upwards [hc'] with k hk
  filter_upwards [hw,hk] with i hi he
  exact he _ hi.2

structure Anchored (a : ℝ) (E : ℕ → Experiment.{u}) (ω : ∀ i, Sample (E i))
    (K : ℝ) (q : ℕ → Probe) (p t : ℝ → ℝ) (P : Path) (ν : ℝ → ProbabilityMeasure ℝ) : Prop
    extends Marginals a E ω K q p t P ν where
  origin : Origin E ω

theorem with_marginals (ha : 0 < a) (hr : Regime Gaussian.design a E)
    (hc : Small (fun i => (E i).μ) (fun i => (E i).clippedCost)) (hq : ProbesCols q) :
    ∃ (E' : ℕ → Experiment.{u}) (ω : ∀ i, Sample (E' i)) (K : ℝ) (p t : ℝ → ℝ)
      (P : Path) (ν : ℝ → ProbabilityMeasure ℝ), Anchored a E' ω K q p t P ν := by
  obtain ⟨ω,K,h,hS,hO⟩ := origin_selection ha hr hc q
  obtain ⟨r,p,t,hr',hc'⟩ := h.clock_subseq
  obtain ⟨s,hs,hC⟩ := hc'.toSelected.calm_subseq
  have hp : Prepared a ((E ∘ r) ∘ s) (fun i => ω (r (s i))) K q p t :=
    ⟨hc'.subseq hs.tendsto_atTop,(hS.subseq hr'.tendsto_atTop).subseq hs.tendsto_atTop,hC⟩
  obtain ⟨u,A,hu,hm⟩ := hp.sample hq
  obtain ⟨P,hP⟩ := hm.column_path
  obtain ⟨v,ν,hv,hν⟩ := hm.toPrepared.marginals hP
  exact ⟨_,_,K,p,t,P,ν,hν,(((hO.subseq hr'.tendsto_atTop).subseq hs.tendsto_atTop).subseq
    hu.tendsto_atTop).subseq hv.tendsto_atTop⟩

variable {ν : ℝ → ProbabilityMeasure ℝ}

theorem Anchored.subseq (h : Anchored a E ω K q p t P ν) {r : ℕ → ℕ}
    (hr : Tendsto r atTop atTop) :
    Anchored a (E ∘ r) (fun i => ω (r i)) K q p t P ν :=
  ⟨h.toMarginals.subseq hr,h.origin.subseq hr⟩

end RegularCapacity.GaussianPath
end

/-!
# The initial law persists throughout any plateau at zero physical time
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open Obstruction LimitClock
universe u
variable {a : ℝ} {E : ℕ → Experiment.{u}}
variable {ω : ∀ i, Sample (E i)} {K : ℝ} {q : ℕ → Probe}
variable {p t : ℝ → ℝ}
open Spectral Endpoint
variable {v : ℕ → ℕ} {x : ℝ}
open Columns
variable {A : ℕ → ℕ → Law}
variable {P : Path}
variable {ν : ℝ → ProbabilityMeasure ℝ}

theorem Anchored.design_small (h : Anchored a E ω K q p t P ν)
    (hx : p x = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ s ∈ Icc (0:ℝ) (physical (E i) x), Bound (Y (E i) s (ω i)) ε := by
  obtain ⟨δ,hδ,hd⟩ := h.origin ε hε
  filter_upwards [hd,(h.phys x).eventually_lt_const (hx.trans_lt hδ)] with i hi he
  exact fun s hs => hi s ⟨hs.1,hs.2.trans he.le⟩

theorem Anchored.zero (h : Anchored a E ω K q p t P ν) (hx : p x = 0) :
    (ν x : Measure ℝ) = Measure.dirac 0 := by
  have hpos := half_pos h.positive
  have hn : (0 : ℝ → ℝ) ≤ fun y => y^2 := fun _ => sq_nonneg _
  have hz : (∫ y, y^2 ∂(ν x : Measure ℝ)) = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add ?_) (integral_nonneg hn)
    intro ε hε
    rw [zero_add]
    have hk := mul_pos hpos hε
    refine (limit_square hε.le (h.rows x)
      (fun _ => rowPop_int _ _ _ (continuous_id.pow 2)) ?_).2
    filter_upwards [h.design_small hx hk,h.regime.aspect.eventually_const_lt
      (half_lt_self h.positive)] with i hi ha
    have he := hi _ (right_mem_Icc.mpr (phys_mem _ _).1)
      (output (E i) (physical (E i) x) (ω i))
    have hl : rowMean (E i) (ω i) (physical (E i) x) (fun y => y^2) ≤ a/2*ε :=
      (div_le_iff₀ (E i).n_pos).2 (he.trans
        (mul_le_mul_of_nonneg_left (output_energy _ _ _) hk.le))
    rw [rowPop_eval _ _ _ (f := fun y => y^2) (continuous_id.pow 2)] at hl
    exact (mul_le_mul_iff_right₀ (hpos.trans ha)).mp
      (hl.trans (mul_le_mul_of_nonneg_right ha.le hε.le))
  have he := (integral_eq_zero_iff_of_nonneg hn
    ((memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).1
      (h.second x).1)).mp hz
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  rw [integral_dirac]
  have ht : (∫ _ : ℝ, f 0 ∂(ν x : Measure ℝ)) = f 0 := by simp
  refine (integral_congr_ae ?_).trans ht
  filter_upwards [he] with y hy
  exact congrArg f (sq_eq_zero_iff.mp hy)

end RegularCapacity.GaussianPath
end
