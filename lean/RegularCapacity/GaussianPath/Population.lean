import RegularCapacity.GaussianPath.RawTests
import RegularCapacity.Columns.Tent

/-!
# Finite empirical states and simultaneous tight subsequences
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open Columns Spectral Obstruction
universe u
variable (e : Experiment.{u}) (w : Sample e)

def counting {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (x : ι → ℝ) (n : ℝ) := ENNReal.ofReal n⁻¹ • Measure.count.map x

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {n : ℝ}

theorem counting_prob (hn : 0 < n) (h : (Fintype.card ι:ℝ) = n) (x : ι → ℝ) :
    IsProbabilityMeasure (counting x n) := by
  have hc : Measure.count (univ : Set ι) = ENNReal.ofReal n := by
    simp [← h]
  constructor
  rw [counting,smul_apply,Measure.map_apply (measurable_of_finite x) MeasurableSet.univ,
    preimage_univ,hc,smul_eq_mul,← ENNReal.ofReal_mul (inv_nonneg.mpr hn.le),
    inv_mul_cancel₀ hn.ne',ENNReal.ofReal_one]

theorem counting_eval (hn : 0 < n) (x : ι → ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ y, f y ∂counting x n) = avg n (fun i => f (x i)) := by
  rw [counting,integral_smul_measure,ENNReal.toReal_ofReal (inv_nonneg.mpr hn.le),
    integral_map (measurable_of_finite x).aemeasurable hf.measurable.aestronglyMeasurable,
    integral_count,smul_eq_mul,avg,div_eq_inv_mul]

def pop (s : ℝ) : Law where
  μ := counting (fun j => X e j s w) e.n
  probability := counting_prob e.n_pos e.card_n _
  support := by
    have hh : ∀ᵐ y ∂Measure.count.map (fun j => X e j s w), y ∈ Icc (-1:ℝ) 1 :=
      (ae_map_iff (measurable_of_finite _).aemeasurable measurableSet_Icc).mpr
        (.of_forall fun j => output_mem e j s w)
    rw [ae_iff,counting,smul_apply,ae_iff.mp hh,smul_zero]

theorem pop_eval (s : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    (pop e w s).eval f = colMean e w s f :=
  counting_eval e.n_pos (fun j => X e j s w) hf

theorem pop_moment (s : ℝ) : (pop e w s).moment = magnitude e s w :=
  pop_eval e w s (f := fun x => x^2) (continuous_id.pow 2)

theorem many_tight {J : Type*} [Countable J] (μ : ℕ → J → ProbabilityMeasure ℝ)
    (ht : ∀ j, IsTightMeasureSet {m | ∃ ν ∈ range (fun i => μ i j), (ν : Measure ℝ) = m}) :
    ∃ (r : ℕ → ℕ) (ν : J → ProbabilityMeasure ℝ), StrictMono r ∧
      ∀ j, Tendsto (fun i => μ (r i) j) atTop (𝓝 (ν j)) := by
  have hh (j) := isCompact_closure_of_isTightMeasureSet (S := range fun i => μ i j) (ht j)
  obtain ⟨ν,_,r,hr,hν⟩ := (isCompact_pi_infinite hh).tendsto_subseq (x := μ)
    (fun i j => subset_closure ⟨i,rfl⟩)
  exact ⟨r,ν,hr,tendsto_pi_nhds.mp hν⟩

theorem many_laws {J : Type*} [Countable J] (M : ℕ → J → Law) :
    ∃ (r : ℕ → ℕ) (A : J → Law), StrictMono r ∧
      ∀ j f, Continuous f → Tendsto (fun i => (M (r i) j).eval f) atTop (𝓝 ((A j).eval f)) := by
  have hh (j) : IsTightMeasureSet {m | ∃ ν ∈ range (fun i => (M i j).prob), (ν : Measure ℝ) = m} := by
    apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
    intro ε hε
    refine ⟨Icc (-1:ℝ) 1,isCompact_Icc,?_⟩
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    exact (ae_iff.mp (M i j).support).le.trans hε.le
  obtain ⟨r,ν,hr,hν⟩ := many_tight (fun i j => (M i j).prob) hh
  refine ⟨r,fun j => clamp (ν j : Measure ℝ),hr,?_⟩
  intro j f hf
  obtain ⟨g,hg⟩ := cutoff_test hf (-1) 1 (by norm_num)
  rw [clamp_eval _ hf]
  simp_rw [← hg]
  apply (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hν j) g).congr
  intro n
  apply integral_congr_ae
  filter_upwards [(M (r n) j).support] with x hx
  exact (hg x).trans (congrArg f (cut_eq hx))

end RegularCapacity.GaussianPath
end

/-!
# Countably many probes for the column equation
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open Columns TopologicalSpace
open scoped Real

abbrev SupportI := Icc (-1:ℝ) 1

def colPair (T : Test) : C(SupportI, ℝ) × C(SupportI, ℝ) :=
  (⟨fun x => T.f x, T.cont.comp continuous_subtype_val⟩,
   ⟨fun x => T.dd x,T.continuous.comp continuous_subtype_val⟩)

def ColDense (T : ℕ → Test) : Prop :=
  ∀ U : Test, ∀ ε : ℝ, 0 < ε → ∃ j, (∀ x ∈ SupportI, |U.f x-(T j).f x| ≤ ε) ∧
    ∀ x ∈ SupportI, |U.dd x-(T j).dd x| ≤ ε

theorem dense_cols : ∃ T, ColDense T := by
  let _ : Nonempty (range colPair) := ⟨⟨_,mem_range_self Test.linear⟩⟩
  obtain ⟨q,hq⟩ := exists_dense_seq (range colPair)
  choose T hT using fun j => (q j).property
  refine ⟨T,?_⟩
  intro U ε hε
  obtain ⟨j,hj⟩ := hq.exists_dist_lt ⟨_,mem_range_self U⟩ hε
  change dist (colPair U) (q j).val < ε at hj
  rw [← hT j,Prod.dist_eq,max_lt_iff] at hj
  refine ⟨j,fun x hx => ?_,fun x hx => ?_⟩
  · rw [← Real.dist_eq]
    exact (ContinuousMap.dist_apply_le_dist (f := (colPair U).1)
      (g := (colPair (T j)).1) ⟨x,hx⟩).trans hj.1.le
  · rw [← Real.dist_eq]
    exact (ContinuousMap.dist_apply_le_dist (f := (colPair U).2)
      (g := (colPair (T j)).2) ⟨x,hx⟩).trans hj.2.le

def ProbesCols (q : ℕ → Probe) : Prop :=
  ∃ T, ColDense T ∧ ∀ k j m, ∃ i, (q i).u = node k j ∧ (q i).col = T m

def colPick (T : ℕ → Test) (k j m : ℕ) : Probe where
  col := T m
  row := Test.linear
  u := node k j
  first := ⟨1,fun _ => by simp [Test.linear]⟩
  second := ⟨0,fun _ => by simp [Test.linear]⟩

theorem col_probes : ∃ q, ProbesCols q := by
  obtain ⟨T,hT⟩ := dense_cols
  let q := fun i : ℕ => colPick T i.unpair.1 i.unpair.2.unpair.1 i.unpair.2.unpair.2
  refine ⟨q,T,hT,fun k j m => ⟨Nat.pair k (Nat.pair j m),?_⟩⟩
  simp only [q,Nat.unpair_pair,colPick,and_self]

end RegularCapacity.GaussianPath
end

/-!
# Weighted empirical integrals as positive functionals
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open Spectral
variable {ι : Type*} [Fintype ι] {n s t C : ℝ}
variable {f g : ℝ → ℝ} {Z W : ι → ℝ → ℝ}

def transport (n : ℝ) (Z W : ι → ℝ → ℝ) (s t : ℝ) (f : ℝ → ℝ) :=
  avg n (fun j => ∫ u in Ioo s t, f (Z j u)*W j u)

theorem transport_delta (hz : ∀ j, Continuous (Z j))
    (hw : ∀ j, IntegrableOn (W j) (Ioo 0 1)) (hf : Continuous f)
    (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1) :
    transport n Z W 0 t f - transport n Z W 0 s f = transport n Z W s t f := by
  rw [transport,transport,transport,← avg_sub]
  apply avg_congr
  intro j
  exact Step.primitive_increment
    (Ito.integrable_product (f := fun x => f (Z j x)) (hf.comp (hz j)).continuousOn (hw j))
    hs ht hr

theorem transport_sub (hz : ∀ j, Continuous (Z j))
    (hw : ∀ j, IntegrableOn (W j) (Ioo 0 1)) (hf : Continuous f) (hg : Continuous g)
    (hs : 0 ≤ s) (hr : t ≤ 1) :
    transport n Z W s t f - transport n Z W s t g =
      transport n Z W s t (fun x => f x-g x) := by
  rw [transport,transport,transport,← avg_sub]
  apply avg_congr
  intro j
  have hi := fun (l : ℝ → ℝ) (hl : Continuous l) =>
    (Ito.integrable_product (f := fun x => l (Z j x)) (hl.comp (hz j)).continuousOn (hw j)).mono_set
      (Ito.relative hs hr)
  simp only [sub_mul]
  exact (integral_sub (hi f hf) (hi g hg)).symm

theorem transport_nonneg (hn : 0 < n) (hw : ∀ j u, 0 ≤ W j u)
    (h : ∀ j u, 0 ≤ f (Z j u)) : 0 ≤ transport n Z W s t f :=
  avg_nonneg hn.le fun j => integral_nonneg fun u => mul_nonneg (h j u) (hw j u)

theorem transport_bound (hn : 0 < n) (hw : ∀ j, IntegrableOn (W j) (Ioo 0 1))
    (hs : 0 ≤ s) (hr : t ≤ 1) (hb : ∀ j u, |f (Z j u)| ≤ C) :
    |transport n Z W s t f| ≤ C * avg n (fun j => ∫ u in Ioo s t, |W j u|) := by
  have hi (j : ι) :
      |∫ u in Ioo s t, f (Z j u)*W j u| ≤ C*(∫ u in Ioo s t, |W j u|) := by
    rw [← integral_const_mul,← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le (((hw j).mono_set (Ito.relative hs hr)).abs.const_mul _)
    exact .of_forall fun u => by
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul_of_nonneg_right (hb _ _) (abs_nonneg _)
  rw [transport,← avg_mul,avg,abs_div,abs_of_pos hn]
  exact div_le_div_of_nonneg_right
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hi j)) hn.le

theorem transport_pos_bound (hn : 0 < n) (hw : ∀ j, IntegrableOn (W j) (Ioo 0 1))
    (hs : 0 ≤ s) (hr : t ≤ 1) (hb : ∀ j u, |f (Z j u)| ≤ C)
    (hp : ∀ j u, 0 ≤ W j u) :
    |transport n Z W s t f| ≤ C * avg n (fun j => ∫ u in Ioo s t, W j u) := by
  simpa only [fun j u => abs_of_nonneg (hp j u)] using transport_bound hn hw hs hr hb

end RegularCapacity.GaussianPath
end

/-!
# The empirical column equation and stability under test approximation
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open Columns Spectral Obstruction
universe u
variable (e : Experiment.{u}) (w : Sample e)
variable {s t C : ℝ} {f g : ℝ → ℝ}

def colPos (j : Fin e.cols) (u : ℝ) := X e j u w
def colW (j : Fin e.cols) (u : ℝ) := colVol e j u w

theorem column_delta (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1) (hf : Continuous f) :
    columnFlow e w 0 t f-columnFlow e w 0 s f = columnFlow e w s t f :=
  transport_delta (Z := colPos e w) (W := colW e w)
    (continuous e w) (fun j => col_time e j w) hf hs ht hr

theorem column_pos (hf : ∀ x ∈ SupportI, 0 ≤ f x) :
    0 ≤ columnFlow e w s t f :=
  transport_nonneg (Z := colPos e w) (W := colW e w) e.n_pos
    (fun _ _ => vol_nonneg e _ _ _) (fun j u => hf _ (output_mem e j u w))

theorem column_cap (hs : 0 ≤ s) (hr : t ≤ 1) (hb : ∀ x ∈ SupportI, |f x| ≤ C) :
    |columnFlow e w s t f| ≤ C*(colMass e s t w/e.n) :=
  transport_pos_bound (Z := colPos e w) (W := colW e w) e.n_pos
    (fun j => col_time e j w) hs hr (fun j u => hb _ (output_mem e j u w))
    (fun _ _ => vol_nonneg e _ _ _)

theorem column_change (hs : 0 ≤ s) (hr : t ≤ 1) (hf : Continuous f) (hg : Continuous g)
    (hb : ∀ x ∈ SupportI, |f x-g x| ≤ C) :
    |columnFlow e w s t f-columnFlow e w s t g| ≤ C*(colMass e s t w/e.n) := by
  have h : columnFlow e w s t f - columnFlow e w s t g =
      columnFlow e w s t (fun x => f x-g x) :=
    transport_sub (Z := colPos e w) (W := colW e w)
      (continuous e w) (fun j => col_time e j w) hf hg hs hr
  rw [h]
  exact column_cap e w hs hr hb

theorem pop_change (s : ℝ) (hb : ∀ x ∈ SupportI, |f x-g x| ≤ C) :
    |colMean e w s f-colMean e w s g| ≤ C := by
  rw [colMean,colMean,← avg_sub,avg,abs_div,abs_of_pos e.n_pos,div_le_iff₀ e.n_pos]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ =>
    hb _ (output_mem e j s w)).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,e.card_n,mul_comm]

theorem col_identity (T : Test) (s t : ℝ) :
    colDefect e T s t w = colMean e w t T.f-colMean e w s T.f-columnFlow e w s t T.dd/2 := by
  rw [colMean,colMean,columnFlow,← avg_sub,← avg_div,← avg_sub,avg]
  simp only [colDefect,discrepancy,Ito.defect,Ito.residual,Pi.zero_apply,
    mul_zero,integral_zero,sub_zero,Pi.smul_apply,smul_eq_mul,div_eq_inv_mul]

theorem col_perturb (hs : 0 ≤ s) (hr : t ≤ 1) {T U : Test}
    (h₀ : ∀ x ∈ SupportI, |T.f x-U.f x| ≤ C)
    (h₂ : ∀ x ∈ SupportI, |T.dd x-U.dd x| ≤ C)
    (hC : 0 ≤ C) (hb : colMass e s t w/e.n ≤ 2) :
    |colDefect e T s t w-colDefect e U s t w| ≤ 3*C := by
  have h1 := abs_le.mp (pop_change e w s h₀)
  have h2 := abs_le.mp (pop_change e w t h₀)
  have h3 := abs_le.mp ((column_change e w hs hr T.continuous U.continuous h₂).trans
    (mul_le_mul_of_nonneg_left hb hC))
  rw [col_identity,col_identity,abs_le]
  constructor <;> linarith only [h1,h2,h3]

end RegularCapacity.GaussianPath
end

/-!
# Convergence of all smooth column tests on the full countable mesh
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

theorem Selected.all_cols (h : Selected a E ω K q) (hq : ProbesCols q)
    (k j : ℕ) (T : Test) :
    Tendsto (fun i => colDefect (E i) T 0 (times (E i) k j) (ω i)) atTop (𝓝 0) := by
  obtain ⟨U,hU,hq'⟩ := hq
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨m,hf,hd⟩ := hU T (ε/6) (by positivity)
  obtain ⟨u,hu,hm⟩ := hq' k j m
  have hh := h.column u
  simp only [errCol,hu,hm] at hh
  filter_upwards [h.trace_cap,Metric.tendsto_nhds.mp hh (ε/2) (by positivity)] with i hi hr
  have hv := phys_mem (E i) (node k j)
  have hb := (mass_mono (E i) (ω i) hv (right_mem_Icc.mpr zero_le_one) hv.2).trans hi
  have he := col_perturb (E i) (ω i) le_rfl hv.2 hf hd (by positivity) hb
  apply (dist_triangle _ (colDefect (E i) (U m) 0 (physical (E i) (node k j)) (ω i)) _).trans_lt
  rw [Real.dist_eq]
  unfold times
  linarith only [he,hr]

def NodeLaw (E : ℕ → Experiment.{u}) (ω : ∀ i, Sample (E i)) (A : ℕ → ℕ → Law) : Prop :=
  ∀ k j f, Continuous f →
    Tendsto (fun i => colMean (E i) (ω i) (times (E i) k j) f) atTop
      (𝓝 ((A k j).eval f))

theorem NodeLaw.subseq (h : NodeLaw E ω A) {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) :
    NodeLaw (E ∘ r) (fun i => ω (r i)) A :=
  fun k j f hf => (h k j f hf).comp hr

theorem node_law_subseq (E : ℕ → Experiment.{u}) (ω : ∀ i, Sample (E i)) :
    ∃ (r : ℕ → ℕ) (A : ℕ → ℕ → Law), StrictMono r ∧
      NodeLaw (E ∘ r) (fun i => ω (r i)) A := by
  obtain ⟨r,B,hr,hB⟩ := many_laws (fun i (v : ℕ × ℕ) => pop (E i) (ω i) (times (E i) v.1 v.2))
  refine ⟨r,fun k j => B (k,j),hr,?_⟩
  intro k j f hf
  exact (hB (k,j) f hf).congr fun i => pop_eval _ _ _ hf

structure Sampled (a : ℝ) (E : ℕ → Experiment.{u}) (ω : ∀ i, Sample (E i))
    (K : ℝ) (q : ℕ → Probe) (p t : ℝ → ℝ) (A : ℕ → ℕ → Law) : Prop
    extends Prepared a E ω K q p t where
  probes : ProbesCols q
  nodes : NodeLaw E ω A

theorem Sampled.subseq (h : Sampled a E ω K q p t A) {r : ℕ → ℕ}
    (hr : Tendsto r atTop atTop) :
    Sampled a (E ∘ r) (fun i => ω (r i)) K q p t A :=
  ⟨h.toPrepared.subseq hr,h.probes,h.nodes.subseq hr⟩

theorem Prepared.sample (h : Prepared a E ω K q p t) (hq : ProbesCols q) :
    ∃ (r : ℕ → ℕ) (A : ℕ → ℕ → Law), StrictMono r ∧
      Sampled a (E ∘ r) (fun i => ω (r i)) K q p t A := by
  obtain ⟨r,B,hr,hB⟩ := node_law_subseq E ω
  exact ⟨r,B,hr,h.subseq hr.tendsto_atTop,hq,hB⟩

end RegularCapacity.GaussianPath
end

/-!
# Column bracket increments identified by the state curve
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
variable {k j k' j' : ℕ} (h : Sampled a E ω K q p t A)
include h

theorem Sampled.moment (k j : ℕ) : (A k j).moment = t (node k j) := by
  have hh := h.nodes k j (fun x => x^2) (continuous_id.pow 2)
  exact tendsto_nhds_unique hh (h.toSynchronized.actual (u := fun _ => node k j) tendsto_const_nhds)

theorem Sampled.initial_col (f : ℝ → ℝ) (hf : Continuous f) :
    Tendsto (fun i => colMean (E i) (ω i) 0 f) atTop (𝓝 ((A 0 0).eval f)) := by
  simpa only [times,node_zero,phys_start] using h.nodes 0 0 f hf

theorem Sampled.cumulative (k j : ℕ) (T : Test) :
    Tendsto (fun i => columnFlow (E i) (ω i) 0 (times (E i) k j) T.dd) atTop
      (𝓝 (2*((A k j).eval T.f-(A 0 0).eval T.f))) := by
  have hh := ((h.nodes k j _ T.cont).sub (h.initial_col _ T.cont)).sub
    (h.toSelected.all_cols h.probes k j T)
  rw [sub_zero] at hh
  refine (hh.const_mul 2).congr fun i => ?_
  rw [col_identity]
  ring

theorem Sampled.increment (hj : node k j ≤ node k' j') (T : Test) :
    Tendsto (fun i => columnFlow (E i) (ω i) (times (E i) k j) (times (E i) k' j') T.dd)
      atTop (𝓝 (2*((A k' j').eval T.f-(A k j).eval T.f))) := by
  have hh := (h.cumulative k' j' T).sub (h.cumulative k j T)
  rw [← mul_sub,sub_sub_sub_cancel_right] at hh
  exact hh.congr fun i => column_delta (E i) (ω i) (phys_mem _ _).1
    (phys_mono _ hj) (phys_mem _ _).2 T.continuous

theorem Sampled.estimate (hj : node k j ≤ node k' j') (T : Test) {C : ℝ}
    (hb : ∀ x ∈ SupportI, |T.dd x| ≤ C) :
    |2*((A k' j').eval T.f-(A k j).eval T.f)| ≤ C*(t (node k' j')-t (node k j)) := by
  have ht := h.toSynchronized.mass (u := fun _ => node k j) (v := fun _ => node k' j')
    tendsto_const_nhds tendsto_const_nhds (.of_forall fun _ => hj)
  exact le_of_tendsto_of_tendsto (h.increment hj T).abs (ht.const_mul C)
    (.of_forall fun i => column_cap (E i) (ω i) (phys_mem _ _).1 (phys_mem _ _).2 hb)

theorem Sampled.monotone (hj : node k j ≤ node k' j') (T : Test)
    (hb : ∀ x ∈ SupportI, 0 ≤ T.dd x) : (A k j).eval T.f ≤ (A k' j').eval T.f := by
  have hh := ge_of_tendsto (h.increment hj T) (.of_forall fun i => column_pos (E i) (ω i) hb)
  linarith only [hh]

end RegularCapacity.GaussianPath
end
