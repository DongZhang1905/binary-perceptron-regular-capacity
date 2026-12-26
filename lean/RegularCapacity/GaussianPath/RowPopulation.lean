import RegularCapacity.GaussianPath.Pullback

/-!
# Tightness of empirical margins under the operator norm event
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

theorem ceiling_of_tail {f : ℕ → ℝ} {C : ℝ}
    (h : ∀ᶠ i in atTop, f i ≤ C) : ∃ B : ℝ, 0 < B ∧ ∀ i, f i ≤ B := by
  obtain ⟨n,hn⟩ := eventually_atTop.1 h
  obtain ⟨b,hb⟩ := ((finite_Iio n).image f).bddAbove
  refine ⟨max 1 (max b C),lt_of_lt_of_le zero_lt_one (le_max_left _ _),fun i => ?_⟩
  apply le_max_of_le_right
  rcases lt_or_ge i n with hi|hi
  · exact le_max_of_le_left (hb (mem_image_of_mem f (mem_Iio.mpr hi)))
  exact le_max_of_le_right (hn i hi)

theorem sq_tight (μ : ℕ → ProbabilityMeasure ℝ) (hi : ∀ i,
    Integrable (fun y => y^2) (μ i : Measure ℝ)) {C : ℝ}
    (hc : ∀ᶠ i in atTop, (∫ y, y^2 ∂(μ i : Measure ℝ)) ≤ C) :
    IsTightMeasureSet {m | ∃ ν ∈ range μ, (ν : Measure ℝ) = m} := by
  obtain ⟨B,hb,hB⟩ := ceiling_of_tail hc
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  by_cases ht : ε = ⊤
  · exact ⟨∅,isCompact_empty,fun _ _ => ht.symm ▸ le_top⟩
  have he := ENNReal.toReal_pos hε.ne' ht
  let R := B/ε.toReal
  have hR : 0 < R := div_pos hb he
  refine ⟨Icc (-√R) √R,isCompact_Icc,?_⟩
  rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) ht).mp
  have hh : (Icc (-√R) √R)ᶜ ⊆ {y : ℝ | R ≤ y^2} := by
    intro y hy
    have hl : √R ≤ |y| := le_of_not_gt fun h => hy (abs_le.mp h.le)
    have hs := pow_le_pow_left₀ (Real.sqrt_nonneg R) hl 2
    change R ≤ y^2
    simpa only [sq_abs,Real.sq_sqrt hR.le] using hs
  apply (measureReal_mono (μ := (μ i : Measure ℝ)) hh).trans
  apply (mul_le_mul_iff_right₀ hR).mp
  rw [show R*ε.toReal = B from div_mul_cancel₀ B he.ne']
  exact (mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ => sq_nonneg _)
    (hi i) R).trans (hB i)

variable (e : Experiment.{u}) (w : Sample e)

def rowPop (s : ℝ) : ProbabilityMeasure ℝ :=
  ⟨counting (fun i => rowValue e i s w) e.m,counting_prob e.m_pos e.card_m _⟩

theorem rowPop_int (s : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f (rowPop e w s : Measure ℝ) := by
  unfold rowPop counting
  apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
  exact (integrable_map_measure hf.measurable.aestronglyMeasurable
    (measurable_of_finite _).aemeasurable).2 .of_finite

theorem rowPop_eval (s : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    rowMean e w s f = e.aspect * ∫ y, f y ∂(rowPop e w s : Measure ℝ) := by
  change _ = _ * ∫ y, f y ∂counting (fun i => rowValue e i s w) e.m
  rw [counting_eval e.m_pos _ hf,rowMean,avg,avg,Experiment.aspect]
  have := e.m_pos
  have := e.n_pos
  field_simp

end RegularCapacity.GaussianPath
end

/-!
# Tightness at any time and the displacement estimate within a clock cell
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

def margins (E : ℕ → Experiment.{u}) (ω : ∀ i, Sample (E i)) (x : ℝ) (i : ℕ) :=
  rowPop (E i) (ω i) (physical (E i) x)

theorem Selected.square_bound (h : Selected a E ω K q) (x : ℝ) :
    ∀ᶠ i in atTop, (∫ y, y^2 ∂(margins E ω x i : Measure ℝ)) ≤ K/(a/2) := by
  filter_upwards [h.design 0,h.regime.aspect.eventually_const_lt (half_lt_self h.positive)]
    with i hi ha
  have he := hi.2.1 _ (phys_mem (E i) x) (output (E i) (physical (E i) x) (ω i))
  have hl : rowMean (E i) (ω i) (physical (E i) x) (fun y => y^2) ≤ K :=
    (div_le_iff₀ (E i).n_pos).2 (he.trans
      (mul_le_mul_of_nonneg_left (output_energy _ _ _) h.bound))
  rw [rowPop_eval _ _ _ (f := fun y => y^2) (continuous_id.pow 2)] at hl
  refine (le_div_iff₀' (half_pos h.positive)).2 ?_
  exact (mul_le_mul_of_nonneg_right ha.le
    (integral_nonneg (fun _ => sq_nonneg _))).trans hl

theorem Selected.tight (h : Selected a E ω K q) (x : ℝ) :
    IsTightMeasureSet {m | ∃ ν ∈ range (margins E ω x), (ν : Measure ℝ) = m} :=
  sq_tight _ (fun _ => rowPop_int _ _ _ (continuous_id.pow 2)) (h.square_bound x)

theorem Selected.row_nodes (h : Selected a E ω K q) :
    ∃ (r : ℕ → ℕ) (μ : ℕ → ℕ → ProbabilityMeasure ℝ), StrictMono r ∧
      ∀ k j, Tendsto (margins (E ∘ r) (fun i => ω (r i)) (node k j))
        atTop (𝓝 (μ k j)) := by
  obtain ⟨r,M,hr,hm⟩ := many_tight
    (fun i (z : ℕ × ℕ) => margins E ω (node z.1 z.2) i)
    (fun z => h.tight (node z.1 z.2))
  exact ⟨r,fun k j => M (k,j),hr,fun k j => hm (k,j)⟩

theorem margin_displacement (e : Experiment.{u}) {w : Sample e} {k j : ℕ} {s : ℝ}
    (hK : 0 ≤ K) (hc : clocksGood e k w) (hy : matrixGood e K k w)
    (hj : j < count k) (hs : s ∈ Icc (times e k j) (times e k (j+1))) :
    avg e.n (fun i => (rowValue e i s w-rowValue e i (times e k j) w)^2) ≤
      6*K*meshWidth k := by
  have hm := (div_le_iff₀ e.n_pos).1 (block_move e hc hj hs)
  let r := times e k j
  have h1 := (hy.2.2 j (Finset.mem_range.mpr hj) s hs (output e s w)).trans
    (mul_le_mul_of_nonneg_left (output_energy _ _ _) (mul_nonneg (width_pos k).le hK))
  have h2 := (hy.2.1 r (phys_mem e _) (output e s w-output e r w)).trans
    (mul_le_mul_of_nonneg_left hm hK)
  apply (div_le_iff₀ e.n_pos).2
  change energy (Y e s w *ᵥ output e s w-Y e r w *ᵥ output e r w) ≤ _
  have he : Y e s w *ᵥ output e s w-Y e r w *ᵥ output e r w =
      (Y e s w-Y e r w) *ᵥ output e s w + Y e r w *ᵥ (output e s w-output e r w) := by
    rw [sub_mulVec,mulVec_sub,sub_add_sub_cancel]
  rw [he]
  refine (square_sum _ _).trans ?_
  exact (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by norm_num : (0:ℝ) ≤ 2)).trans
    (le_of_eq (by ring))

end RegularCapacity.GaussianPath
end

/-!
# Identifying a limit from meshes and a single convergent subsequence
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

theorem lift_dimension {g : ℕ → ℝ} {z : ℝ} :
    Tendsto (fun r : ℕ × ℕ => g r.2) refineLimit (𝓝 z) ↔ Tendsto g atTop (𝓝 z) := by
  simp only [Metric.tendsto_nhds,refineLimit,eventually_curry_iff,eventually_const]

theorem recover_mesh {f : ℕ × ℕ → ℝ} {g : ℕ → ℝ} {z : ℝ}
    (hf : Tendsto f refineLimit (𝓝 z))
    (hg : ∀ k, Tendsto (fun i => f (k,i)) atTop (𝓝 (g k))) :
    Tendsto g atTop (𝓝 z) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hh := eventually_curry_iff.1 (Metric.tendsto_nhds.1 hf _ (half_pos hε))
  filter_upwards [hh] with k hk
  exact lt_of_le_of_lt (le_of_tendsto ((hg k).dist (tendsto_const_nhds (x := z)))
    (hk.mono fun _ hi => hi.le)) (half_lt_self hε)

/-- The inner limit uses dimension, the outer one mesh resolution. The subsequence
    only needs to identify the value at a single prescribed clock time. -/
theorem recover_on_cells {f : ℕ × ℕ → ℝ} {g h : ℕ → ℝ} {z : ℝ} {r : ℕ → ℕ}
    (hr : Tendsto r atTop atTop)
    (hf : ∀ k, Tendsto (fun i => f (k,i)) atTop (𝓝 (g k)))
    (hd : Tendsto (fun u : ℕ × ℕ => h u.2-f u) refineLimit (𝓝 0))
    (hz : Tendsto (h ∘ r) atTop (𝓝 z)) :
    Tendsto f refineLimit (𝓝 z) ∧ Tendsto h atTop (𝓝 z) := by
  have hs := (lift_dimension.2 hz).sub (hd.comp (sub_curry hr))
  simp only [Function.comp_apply,sub_sub_cancel,sub_zero] at hs
  have hm := recover_mesh (g := g) hs (fun k => (hf k).comp hr)
  have hl := iterated_limit (.of_forall hf) hm
  refine ⟨hl,lift_dimension.1 ?_⟩
  simpa only [sub_add_cancel,zero_add] using hd.add hl

def stateAt (E : ℕ → Experiment.{u}) (ω : ∀ i, Sample (E i)) (x : ℝ)
    (f : ℝ → ℝ) (i : ℕ) := rowMean (E i) (ω i) (physical (E i) x) f

theorem Synchronized.compare_row (h : Synchronized a E ω K q p t)
    (hv : Covers v x) {f : ℝ → ℝ} (hf : Modulus univ f) :
    Tendsto (fun r : ℕ × ℕ => stateAt E ω x f r.2-readRow E ω v f r) refineLimit (𝓝 0) := by
  have hw : Tendsto (fun r : ℕ × ℕ => 6*K*meshWidth r.1) refineLimit (𝓝 0) := by
    refine iterated_limit (g := fun k => 6*K*meshWidth k) (.of_forall fun _ =>
      tendsto_const_nhds) ?_
    simpa only [mul_zero] using width_zero.const_mul (6*K)
  unfold stateAt readRow rowMean
  refine hf.averages (I := ℕ × ℕ) (ι := fun r => Fin (E r.2).rows)
    (n := fun r => (E r.2).n) (l := refineLimit) (u := fun r i => rowValue (E r.2) i (physical (E r.2) x) (ω r.2))
    (w := fun r i => rowValue (E r.2) i (leftAt E v r) (ω r.2))
    (fun r => (E r.2).n_pos) h.positive.le h.card (fun _ _ => trivial) (fun _ _ => trivial)
    hw ?_
  refine eventually_curry_iff.2 (.of_forall fun k => ?_)
  filter_upwards [h.clocks k,h.design k] with i hc hy
  exact margin_displacement (E i) (s := physical (E i) x) h.bound hc hy (hv.cell k)
    ⟨phys_mono (E i) (hv.mem k).1,phys_mono (E i) (hv.mem k).2⟩

end RegularCapacity.GaussianPath
end

/-!
# Weak convergence of the margin laws at every clock time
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

theorem margins_mean {μ : ProbabilityMeasure ℝ}
    (h : Selected a E ω K q) (hc : Tendsto (margins E ω x) atTop (𝓝 μ))
    {f : ℝ → ℝ} (hf : Continuous f) (hb : ∃ C, ∀ y, ‖f y‖ ≤ C) :
    Tendsto (stateAt E ω x f) atTop (𝓝 (a * ∫ y, f y ∂(μ : Measure ℝ))) := by
  obtain ⟨C,hC⟩ := hb
  have hh := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hc
    (.ofNormedAddCommGroup f hf C hC)
  exact (h.regime.aspect.mul hh).congr fun i => (rowPop_eval _ _ _ hf).symm

theorem Synchronized.margins_at (h : Synchronized a E ω K q p t)
    {M : ℕ → ℕ → ProbabilityMeasure ℝ}
    (hm : ∀ k j, Tendsto (margins E ω (node k j)) atTop (𝓝 (M k j)))
    (hv : Covers v x) : ∃ ν, Tendsto (margins E ω x) atTop (𝓝 ν) := by
  obtain ⟨ν,_,r,hr,hν⟩ := (isCompact_closure_of_isTightMeasureSet
    (S := range (margins E ω x)) (h.tight x)).tendsto_subseq
    (x := margins E ω x) (fun i => subset_closure ⟨i,rfl⟩)
  refine ⟨ν,tendsto_iff_forall_lipschitz_integral_tendsto.mpr ?_⟩
  rintro f ⟨C,hC⟩ ⟨L,hL⟩
  have hb (y : ℝ) : ‖f y‖ ≤ C+‖f 0‖ :=
    (norm_le_norm_sub_add (f y) (f 0)).trans
      (add_le_add_left (by simpa only [dist_eq_norm] using hC y 0) _)
  have hd := h.compare_row hv
    (modulus_of_uniform hL.uniformContinuous.uniformContinuousOn (fun y _ => hb y))
  have hz := margins_mean (x := x) (h.toSelected.subseq hr.tendsto_atTop)
    hν hL.continuous ⟨_,hb⟩
  have hi (k : ℕ) := margins_mean h.toSelected (hm k (v k)) hL.continuous ⟨_,hb⟩
  have he := (recover_on_cells (g := fun k => a * ∫ y, f y ∂(M k (v k) : Measure ℝ))
    (h := stateAt E ω x f) hr.tendsto_atTop hi hd hz).2.div h.regime.aspect h.positive.ne'
  rw [mul_div_cancel_left₀ _ h.positive.ne'] at he
  apply he.congr
  intro i
  rw [Pi.div_apply,stateAt,rowPop_eval _ _ _ hL.continuous,mul_div_cancel_left₀]
  · rfl
  exact (div_pos (E i).m_pos (E i).n_pos).ne'

theorem Synchronized.margins_all (h : Synchronized a E ω K q p t)
    {M : ℕ → ℕ → ProbabilityMeasure ℝ}
    (hm : ∀ k j, Tendsto (margins E ω (node k j)) atTop (𝓝 (M k j))) :
    ∃ ν : ℝ → ProbabilityMeasure ℝ, ∀ x, Tendsto (margins E ω x) atTop (𝓝 (ν x)) := by
  suffices ∀ x, ∃ μ, Tendsto (margins E ω x) atTop (𝓝 μ) from Classical.axiomOfChoice this
  intro y
  let z := max 0 (min y 2)
  have hz : z ∈ Icc (0:ℝ) 2 := ⟨le_max_left _ _,max_le (by norm_num) (min_le_right _ _)⟩
  obtain ⟨v,hv⟩ := cells_cover hz
  obtain ⟨μ,hμ⟩ := h.margins_at hm hv
  refine ⟨μ,hμ.congr fun i => ?_⟩
  unfold margins
  by_cases hl : y ≤ 0
  · rw [show z = 0 from max_eq_left ((min_le_left _ _).trans hl),phys_left _ hl]
  by_cases hr : 2 ≤ y
  · have hu : physical (E i) y = physical (E i) 2 :=
      le_antisymm ((phys_mem _ _).2.trans_eq (phys_end _).symm) (phys_mono _ hr)
    rw [show z = 2 by simp [z,min_eq_right hr],hu]
  rw [show z = y by unfold z; rw [min_eq_left (not_le.mp hr).le,
    max_eq_right (not_le.mp hl).le]]

end RegularCapacity.GaussianPath
end

/-!
# A uniform second moment bound survives the weak limit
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

theorem limit_square {μ : ℕ → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
    {B : ℝ} (hB : 0 ≤ B)
    (ht : Tendsto μ atTop (𝓝 ν))
    (hi : ∀ i, Integrable (fun y => y^2) (μ i : Measure ℝ))
    (hb : ∀ᶠ i in atTop, (∫ y, y^2 ∂(μ i : Measure ℝ)) ≤ B) :
    MemLp id 2 (ν : Measure ℝ) ∧ (∫ y, y^2 ∂(ν : Measure ℝ)) ≤ B := by
  let f (n : ℕ) (y : ℝ) := min (n:ℝ) (y^2)
  have hc (n) : Continuous (f n) := continuous_const.min (continuous_id.pow 2)
  have hn (n) (y) : 0 ≤ f n y := le_min (Nat.cast_nonneg _) (sq_nonneg _)
  let F (n : ℕ) := BoundedContinuousFunction.ofNormedAddCommGroup (f n) (hc n) n
    (fun y => by rw [Real.norm_eq_abs,abs_of_nonneg (hn n y)]; exact min_le_left _ _)
  have hf (n) : (∫ y, f n y ∂(ν : Measure ℝ)) ≤ B := by
    apply le_of_tendsto (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 ht (F n))
    filter_upwards [hb] with i h
    exact (integral_mono ((F n).integrable _) (hi i) (fun y => min_le_right _ _)).trans h
  let g := fun n y => ENNReal.ofReal (f n y)
  have hg (n) : Measurable (g n) := (hc n).measurable.ennreal_ofReal
  have hm : Monotone g := fun _ _ h y =>
    ENNReal.ofReal_le_ofReal (min_le_min (Nat.cast_le.mpr h) le_rfl)
  have he (y : ℝ) : ENNReal.ofReal (y^2) = ⨆ n, g n y := by
    obtain ⟨n,hn'⟩ := exists_nat_ge (y^2)
    exact le_antisymm (le_iSup_of_le n (le_of_eq (by simp only [g,f,min_eq_right hn'])))
      (iSup_le (fun _ => ENNReal.ofReal_le_ofReal (min_le_right _ _)))
  have hl : (∫⁻ y, ENNReal.ofReal (y^2) ∂(ν : Measure ℝ)) ≤ ENNReal.ofReal B := by
    simp_rw [he]
    rw [lintegral_iSup hg hm]
    refine iSup_le fun n => ?_
    exact (ofReal_integral_eq_lintegral_ofReal ((F n).integrable _)
      (.of_forall (hn n))).symm.le.trans (ENNReal.ofReal_le_ofReal (hf n))
  have hnn : 0 ≤ᵐ[(ν : Measure ℝ)] (fun y => y^2) := .of_forall fun _ => sq_nonneg _
  have hs : Integrable (fun y => y^2) (ν : Measure ℝ) :=
    ⟨(measurable_id.pow_const 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hnn).2 (hl.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨(memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).2 hs,?_⟩
  exact (ENNReal.ofReal_le_ofReal_iff hB).mp
    ((ofReal_integral_eq_lintegral_ofReal hs hnn).le.trans hl)

end RegularCapacity.GaussianPath
end
