import RegularCapacity.GaussianPath.Marginals

/-!
# One spatial test for the drift and the quadratic variation
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open Obstruction Spectral Endpoint Matrix
universe u
variable (e : Experiment.{u}) (w : Sample e)
variable {s t K C : ℝ} {f g : ℝ → ℝ}

inductive Channel
  | drift
  | variance
  deriving DecidableEq

instance : Countable Channel := by
  let f : Channel → Bool := fun b => decide (b = .drift)
  exact Function.Injective.countable (f := f) (by
    intro a b h
    cases a <;> cases b <;> simp_all [f])

def channel (b : Channel) (i : Fin e.rows) (s : ℝ) :=
  match b with
  | .drift => velocity e i s w
  | .variance => rowVol e i s w

def margin (i : Fin e.rows) (s : ℝ) := rowValue e i s w

def flow (b : Channel) (s t : ℝ) (f : ℝ → ℝ) :=
  transport e.n (margin e w) (channel e w b) s t f

theorem drift_eq (s t : ℝ) (f : ℝ → ℝ) :
    flow e w .drift s t f = driftFlow e w s t f := rfl

theorem variance_eq (s t : ℝ) (f : ℝ → ℝ) :
    flow e w .variance s t f = varianceFlow e w s t f := rfl

theorem channel_int (b : Channel) (i : Fin e.rows) :
    IntegrableOn (channel e w b i) (Ioo 0 1) := by
  cases b
  · exact velocity_int e i w
  · exact row_time e i w

theorem flow_delta (b : Channel) (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1)
    (hf : Continuous f) :
    flow e w b 0 t f - flow e w b 0 s f = flow e w b s t f :=
  transport_delta (Z := margin e w) (fun i => row_cont e i w)
    (channel_int e w b) hf hs ht hr

theorem flow_sub (b : Channel) (hs : 0 ≤ s) (hr : t ≤ 1)
    (hf : Continuous f) (hg : Continuous g) :
    flow e w b s t f - flow e w b s t g = flow e w b s t (fun y => f y-g y) :=
  transport_sub (Z := margin e w) (fun i => row_cont e i w)
    (channel_int e w b) hf hg hs hr

theorem flow_smul (b : Channel) (s t r : ℝ) (f : ℝ → ℝ) :
    flow e w b s t (fun y => r*f y) = r * flow e w b s t f := by
  simp only [flow,transport,mul_assoc,integral_const_mul,avg_mul]

theorem flow_pos (s t : ℝ) (hf : ∀ y, 0 ≤ f y) : 0 ≤ flow e w .variance s t f :=
  transport_nonneg (Z := margin e w) (W := channel e w .variance) e.n_pos
    (fun _ _ => vol_nonneg e _ _ _) (fun _ _ => hf _)

theorem row_vol_total (h : Bound (Y e s w) K) :
    (∑ i, rowVol e i s w) ≤ 2*(K*(∑ j, colVol e j s w) + e.m) := by
  have hh := diffusion_size e.n_pos h (V e w s) (output e s w)
  rw [← frob_rows,← frob_rows,e.card_m] at hh
  refine hh.trans ?_
  have ht := mul_le_of_le_one_right e.m_pos.le (mag_range e s w).2
  exact mul_le_mul_of_nonneg_left (add_le_add_right ht _) (by norm_num)

theorem channel_cost (b : Channel) (hK : 0 ≤ K) (h : Bound (Y e s w) K) :
    (∑ i, |channel e w b i s|) ≤ (2*K+1)*(∑ j, colVol e j s w) + 2*e.m := by
  have hn : 0 ≤ ∑ j, colVol e j s w := Finset.sum_nonneg fun _ _ => vol_nonneg e _ _ _
  cases b with
  | variance =>
    have he (i) : |channel e w .variance i s| = rowVol e i s w :=
      abs_of_nonneg (vol_nonneg e _ _ _)
    simp only [he]
    linarith only [row_vol_total e w h,hn]
  | drift =>
    have hg : (∑ i, |channel e w .drift i s|) ≤ ∑ i, ((velocity e i s w)^2 + 1) := by
      refine Finset.sum_le_sum fun i _ => ?_
      change |velocity e i s w| ≤ _
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (velocity e i s w-1),sq_nonneg (velocity e i s w+1)]
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,e.card_m] at hg
    have ht : (∑ i, velocity e i s w ^ 2) ≤ ∑ j, colVol e j s w := total_velocity_sq e s w
    linarith only [ht,hg,e.m_pos,mul_nonneg hK hn]

end RegularCapacity.GaussianPath
end

/-!
# A common finite-dimensional bound on the variation of the two row fluxes
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open Obstruction Spectral Endpoint Matrix
universe u
variable (e : Experiment.{u}) (w : Sample e)
variable {s t K C : ℝ} {f g : ℝ → ℝ}

def effort (s t K : ℝ) := (2*K+1)*(colMass e s t w/e.n) + 2*e.aspect*(t-s)

theorem effort_ge (hK : 0 ≤ K) (ht : s ≤ t) : 0 ≤ effort e w s t K := by
  have hm := mass_pos e s t w
  have := e.n_pos
  have ha : 0 < e.aspect := div_pos e.m_pos e.n_pos
  have := sub_nonneg.mpr ht
  unfold effort
  positivity

theorem integrated_cost_of_bound (b : Channel) (B : ℝ) (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1)
    (h : ∀ u ∈ Icc s t, (∑ i, |channel e w b i u|) ≤ B*(∑ j, colVol e j u w) + 2*e.m) :
    avg e.n (fun i => ∫ u in Ioo s t, |channel e w b i u|) ≤
      B*(colMass e s t w/e.n) + 2*e.aspect*(t-s) := by
  let μ := volume.restrict (Ioo s t)
  have hi (i) (_ : i ∈ Finset.univ) : Integrable (fun u => |channel e w b i u|) μ :=
    ((channel_int e w b i).mono_set (Ito.relative hs hr)).abs
  have hj (j) (_ : j ∈ Finset.univ) : Integrable (fun u => colVol e j u w) μ :=
    (col_time e j w).mono_set (Ito.relative hs hr)
  have hu := integrable_finsetSum _ hj
  have hc : Integrable (fun _ => 2*e.m) μ := integrable_const _
  have hh : (∫ u, ∑ i, |channel e w b i u| ∂μ) ≤
      ∫ u, B*(∑ j, colVol e j u w) + 2*e.m ∂μ := by
    apply integral_mono_ae (integrable_finsetSum _ hi) ((hu.const_mul _).add hc)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu'
    exact h _ (Ioo_subset_Icc_self hu')
  rw [integral_finsetSum _ hi,integral_add (hu.const_mul _) hc,integral_const_mul,
    integral_finsetSum _ hj,integral_const,smul_eq_mul] at hh
  have he : μ.real univ = t-s := block_p e ht w id id id
  rw [he] at hh
  have he' : (∑ j, ∫ u, colVol e j u w ∂μ) = colMass e s t w := rfl
  rw [he'] at hh
  exact (div_le_div_of_nonneg_right hh e.n_pos.le).trans
    (le_of_eq (by unfold Experiment.aspect; ring))

theorem integrated_cost (b : Channel) (hK : 0 ≤ K) (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1)
    (h : ∀ u ∈ Icc s t, Bound (Y e u w) K) :
    avg e.n (fun i => ∫ u in Ioo s t, |channel e w b i u|) ≤ effort e w s t K :=
  integrated_cost_of_bound e w b (2*K+1) hs ht hr
    (fun _ hu => channel_cost e w b hK (h _ hu))

theorem flow_bound (b : Channel) (hK : 0 ≤ K) (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1)
    (h : ∀ u ∈ Icc s t, Bound (Y e u w) K) (hf : ∀ y, |f y| ≤ C) :
    |flow e w b s t f| ≤ C * effort e w s t K :=
  (transport_bound (Z := margin e w) e.n_pos (channel_int e w b) hs hr
    (fun _ _ => hf _)).trans (mul_le_mul_of_nonneg_left
      (integrated_cost e w b hK hs ht hr h) ((abs_nonneg _).trans (hf 0)))

theorem flow_compare (b : Channel) (hK : 0 ≤ K) (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1)
    (h : ∀ u ∈ Icc s t, Bound (Y e u w) K)
    (hf : Continuous f) (hg : Continuous g) (hh : ∀ y, |f y-g y| ≤ C) :
    |flow e w b s t f - flow e w b s t g| ≤ C * effort e w s t K := by
  rw [flow_sub e w b hs hr hf hg]
  exact flow_bound e w b hK hs ht hr h hh

end RegularCapacity.GaussianPath
end

/-!
# Countable uniform approximation of finite families with compact support
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open TopologicalSpace Columns
open scoped BoundedContinuousFunction

abbrev Trial := CompactlySupportedContinuousMap ℝ ℝ

def boundedBy {I : Type*} (F : I → Trial) (k : ℕ) :=
  ∀ i y, y ∉ Icc (-(k:ℝ)) k → F i y = 0

theorem boundedBy_exists {I : Type*} [Fintype I] (F : I → Trial) : ∃ k, boundedBy F k := by
  have hc : IsCompact (⋃ i, tsupport (F i)) :=
    isCompact_iUnion (fun i => (F i).hasCompactSupport)
  obtain ⟨B,hB⟩ := (hc.image continuous_abs).bddAbove
  obtain ⟨k,hk⟩ := exists_nat_ge B
  refine ⟨k,fun i y hy => by_contra fun he => hy ?_⟩
  have hm : y ∈ ⋃ i, tsupport (F i) :=
    mem_iUnion.mpr ⟨i,subset_closure (show y ∈ Function.support (F i) from he)⟩
  exact abs_le.mp ((hB (mem_image_of_mem _ hm)).trans hk)

def TestDense {I S : Type*} (F : S → I → Trial) (q : ℕ → S) : Prop :=
  ∀ s ε, 0 < ε → ∃ j, ∀ i y, |F s i y-F (q j) i y| ≤ ε

theorem dense_trials {I S : Type*} [Fintype I] (F : S → I → Trial)
    (z : S) (hz : ∀ i y, F z i y = 0) : ∃ q, TestDense F q := by
  have aux (k : ℕ) : ∃ q : ℕ → S, ∀ s, boundedBy (F s) k → ∀ ε : ℝ, 0 < ε →
      ∃ j, ∀ i y, |F s i y - F (q j) i y| ≤ ε := by
    let L := {s : S // boundedBy (F s) k}
    let K := Icc (-(k:ℝ)) k
    let H (s : L) (i : I) : C(K, ℝ) :=
      ⟨fun x => F s.val i x, (F s.val i).continuous.comp continuous_subtype_val⟩
    let zz : L := ⟨z,fun i y _ => hz i y⟩
    let _ : Nonempty (range H) := ⟨⟨_,mem_range_self zz⟩⟩
    obtain ⟨r,hr⟩ := exists_dense_seq (range H)
    choose q hq using fun j => (r j).property
    refine ⟨fun j => (q j).val,fun s hs ε hε => ?_⟩
    obtain ⟨j,hj⟩ := hr.exists_dist_lt ⟨_,mem_range_self (f := H) ⟨s,hs⟩⟩ hε
    change dist (H ⟨s,hs⟩) (r j).val < ε at hj
    rw [← hq j] at hj
    refine ⟨j,fun i y => ?_⟩
    by_cases hy : y ∈ K
    · rw [← Real.dist_eq]
      exact (ContinuousMap.dist_apply_le_dist (f := H ⟨s,hs⟩ i)
        (g := H (q j) i) ⟨y,hy⟩).trans ((dist_le_pi_dist _ _ i).trans hj.le)
    simp only [hs i y hy,(q j).property i y hy,sub_zero,abs_zero,hε.le]
  choose q hq using aux
  refine ⟨fun j => q j.unpair.1 j.unpair.2,fun s ε hε => ?_⟩
  obtain ⟨k,hk⟩ := boundedBy_exists (F s)
  obtain ⟨j,hj⟩ := hq k s hk ε hε
  exact ⟨Nat.pair k j,by simpa only [Nat.unpair_pair] using hj⟩

theorem dense_single :
    ∃ q : ℕ → Trial, ∀ f : Trial, ∀ ε : ℝ, 0 < ε → ∃ j, ∀ y, |f y - (q j) y| ≤ ε := by
  obtain ⟨q,hq⟩ := dense_trials (fun f : Trial => fun _ : Unit => f) 0 (by simp)
  refine ⟨q,fun f ε hε => ?_⟩
  obtain ⟨j,hj⟩ := hq f ε hε
  exact ⟨j,hj ()⟩

end RegularCapacity.GaussianPath
end

/-!
# Extending the convergent family of time primitives
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set


theorem extract_countable {I : Type*} [Countable I] (f : ℕ → I → ℝ)
    (hf : ∀ i, ∃ C, ∀ᶠ n in atTop, |f n i| ≤ C) :
    ∃ (r : ℕ → ℕ) (g : I → ℝ), StrictMono r ∧
      ∀ i, Tendsto (fun n => f (r n) i) atTop (𝓝 (g i)) := by
  choose c hc using hf
  choose C hC hb using fun i => ceiling_of_tail (hc i)
  have hi (n i) : f n i / C i ∈ Icc (-1:ℝ) 1 := by
    apply abs_le.mp
    rw [abs_div,abs_of_pos (hC i)]
    exact (div_le_one (hC i)).2 (hb i n)
  obtain ⟨r,g,hr,hg⟩ := diag_compact hi
  refine ⟨r,fun i => g i * C i,hr,fun i => ?_⟩
  exact ((hg i).mul_const (C i)).congr fun n => div_mul_cancel₀ _ (hC i).ne'

theorem limit_approx {f : ℕ → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ (g : ℕ → ℝ) (x : ℝ), Tendsto g atTop (𝓝 x) ∧
      ∀ᶠ i in atTop, |f i-g i| ≤ ε) : ∃ z, Tendsto f atTop (𝓝 z) := by
  apply cauchySeq_tendsto_of_complete
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  obtain ⟨g,x,hg,he⟩ := h (ε/4) (by positivity)
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hg.cauchySeq (ε/4) (by positivity)
  obtain ⟨M,hM⟩ := eventually_atTop.1 he
  refine ⟨max N M,fun i hi j hj => ?_⟩
  have hv := hN i ((le_max_left _ _).trans hi) j ((le_max_left _ _).trans hj)
  have hi' := hM i ((le_max_right _ _).trans hi)
  have hj' := hM j ((le_max_right _ _).trans hj)
  rw [← Real.dist_eq] at hi' hj'
  linarith only [dist_triangle (f i) (g i) (f j),dist_triangle (g i) (g j) (f j),
    dist_comm (f j) (g j),hv,hi',hj',hε]

end RegularCapacity.GaussianPath
end
