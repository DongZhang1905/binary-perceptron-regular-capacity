import RegularCapacity.LimitClock.Sequential

/-!
# Subsequences with common limits for physical, expected and realized time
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

structure Synchronized (a : ℝ) (E : ℕ → Experiment.{u}) (ω : ∀ i, Sample (E i))
    (K : ℝ) (q : ℕ → Probe) (p t : ℝ → ℝ) : Prop extends Selected a E ω K q where
  pair : Pair p t
  phys : ∀ x, Tendsto (fun i => physical (E i) x) atTop (𝓝 (p x))
  var : ∀ x, Tendsto (fun i => varianceTime (E i) x) atTop (𝓝 (t x))

theorem phys_left (e : Experiment) {x : ℝ} (hx : x ≤ 0) :
    physical e x = physical e 0 :=
  le_antisymm (phys_mono _ hx) ((phys_start _).trans_le (phys_mem _ _).1)

theorem Selected.synchronize (h : Selected a E ω K q)
    (hp : ∀ x, Tendsto (fun i => physical (E i) x) atTop (𝓝 (p x)))
    (ht : ∀ x, Tendsto (fun i => varianceTime (E i) x) atTop (𝓝 (t x))) :
    Synchronized a E ω K q p t := by
  have p₀ : p 0 = 0 := tendsto_nhds_unique (hp 0)
    (by simp only [phys_start]; exact tendsto_const_nhds)
  have p₂ : p 2 = 1 := tendsto_nhds_unique (hp 2)
    (by simp only [phys_end]; exact tendsto_const_nhds)
  have t₂ : t 2 = 1 := tendsto_nhds_unique (ht 2)
    (by simp only [varianceTime,phys_end]; exact h.mean_end)
  have lp (x : ℝ) (hx : x ≤ 0) : p x = p 0 := tendsto_nhds_unique (hp x)
    ((hp 0).congr fun i => (phys_left _ hx).symm)
  have lt (x : ℝ) (hx : x ≤ 0) : t x = t 0 := tendsto_nhds_unique (ht x)
    ((ht 0).congr fun i => congrArg (meanSize (E i)) (phys_left _ hx).symm)
  refine ⟨h,⟨⟨limit_mono (fun i => phys_mono (E i)) hp,
    limit_lip (fun i => phys_lip (E i)) hp,
    limit_range (fun i => phys_mem (E i)) hp, lp,p₂⟩,
    ⟨limit_mono (fun i => var_mono (E i)) ht,
    limit_lip (fun i => var_lip (E i)) ht,
    limit_range (fun i => var_mem (E i)) ht,lt,t₂⟩,p₀,?_⟩,hp,ht⟩
  intro x
  have lo := (hp 0).add (ht 0)
  have hi := (hp 2).add (ht 2)
  rw [p₀,zero_add] at lo
  rw [p₂,t₂,one_add_one_eq_two] at hi
  refine tendsto_nhds_unique ((hp x).add (ht x))
    ((lo.max (hi.min tendsto_const_nhds)).congr fun i => ?_)
  rw [clock_identity (E i) x]
  simp only [phys_start,phys_end,varianceTime]
  rfl

theorem Selected.clock_subseq (h : Selected a E ω K q) :
    ∃ r p t, StrictMono r ∧
      Synchronized a (E ∘ r) (fun i => ω (r i)) K q p t := by
  obtain ⟨r,p,hr,hp⟩ := seq_lip (fun i => phys_lip (E i)) (fun i => phys_mem (E i))
  obtain ⟨s,t,hs,ht⟩ := seq_lip (fun i => var_lip (E (r i))) (fun i => var_mem (E (r i)))
  exact ⟨r ∘ s,p,t,hr.comp hs,(h.subseq (hr.comp hs).tendsto_atTop).synchronize
    (fun x => (hp x).comp hs.tendsto_atTop) ht⟩

theorem Synchronized.subseq (h : Synchronized a E ω K q p t) {r : ℕ → ℕ}
    (hr : Tendsto r atTop atTop) :
    Synchronized a (E ∘ r) (fun i => ω (r i)) K q p t :=
  ⟨h.toSelected.subseq hr,h.pair,fun x => (h.phys x).comp hr,fun x => (h.var x).comp hr⟩

end RegularCapacity.GaussianPath
end

/-!
# Clock limits for varying endpoints and actual bracket increments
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
variable (h : Synchronized a E ω K q p t)

theorem moving_time {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} (hl : ∀ n, LipschitzWith 1 (f n))
    (hf : ∀ x, Tendsto (fun i => f i x) atTop (𝓝 (g x)))
    {v : ℕ → ℝ} {x : ℝ} (hx : Tendsto v atTop (𝓝 x)) :
    Tendsto (fun i => f i (v i)) atTop (𝓝 (g x)) := by
  have ht : Tendsto (fun i => dist (v i) x + dist (f i x) (g x)) atTop (𝓝 0) := by
    simpa only [add_zero] using (tendsto_iff_dist_tendsto_zero.mp hx).add
      (tendsto_iff_dist_tendsto_zero.mp (hf x))
  exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
    (fun i => (dist_triangle _ (f i x) _).trans (add_le_add_left
      (by simpa using (hl i).dist_le_mul (v i) x) _)) ht)

include h
variable {u v : ℕ → ℝ} {x y : ℝ}

theorem Synchronized.moving_phys (hx : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun i => physical (E i) (u i)) atTop (𝓝 (p x)) :=
  moving_time (fun i => phys_lip (E i)) h.phys hx

theorem Synchronized.moving_var (hx : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun i => varianceTime (E i) (u i)) atTop (𝓝 (t x)) :=
  moving_time (fun i => var_lip (E i)) h.var hx

theorem Synchronized.actual (hx : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun i => magnitude (E i) (physical (E i) (u i)) (ω i)) atTop (𝓝 (t x)) := by
  have hv : Tendsto (fun i => centeredSize (E i) (physical (E i) (u i)) (ω i))
      atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [h.energy ε hε] with i hi
    rw [Real.dist_eq,sub_zero]
    exact hi _ (phys_mem _ _)
  have hh := hv.add (h.moving_var hx)
  rw [zero_add] at hh
  exact hh.congr fun i => sub_add_cancel _ _

theorem Synchronized.mass (hx : Tendsto u atTop (𝓝 x)) (hy : Tendsto v atTop (𝓝 y))
    (huv : ∀ᶠ i in atTop, u i ≤ v i) :
    Tendsto (fun i => colMass (E i) (physical (E i) (u i)) (physical (E i) (v i))
      (ω i)/(E i).n) atTop (𝓝 (t y-t x)) := by
  have hv : Tendsto (fun i => massError (E i) (physical (E i) (u i)) (physical (E i) (v i))
      (ω i)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [h.trace ε hε,huv] with i hi hh
    rw [Real.dist_eq,sub_zero]
    exact hi _ _ (phys_mem _ _).1 (phys_mono _ hh) (phys_mem _ _).2
  have hh := hv.add ((h.moving_var hy).sub (h.moving_var hx))
  rw [zero_add] at hh
  exact hh.congr fun i => sub_add_cancel _ _

end RegularCapacity.GaussianPath
end

/-!
# Admissible weights on physical intervals
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open Obstruction Matrix Spectral Endpoint
open scoped Real
universe u
variable (e : Experiment.{u}) {s t D : ℝ}
variable {d z : ℝ → ℝ}

theorem col_positive (hz : ColumnAdmissible z) (x : ℝ) : 0 < z x := by
  obtain ⟨_,_,hc,_,h⟩ := hz
  exact hc.trans_le (h x).1

theorem row_bounded (hd : RowAdmissible d) : ∃ D, 0 ≤ D ∧ ∀ x, d x ∈ Icc 0 D := by
  obtain ⟨D,h⟩ := hd.2.1.exists_bound_of_continuous hd.1
  exact ⟨D,(norm_nonneg _).trans (h 0),fun x =>
    ⟨hd.2.2 x,(le_abs_self _).trans (by simpa using h x)⟩⟩

def minTime (s t : ℝ) (f : ℝ → ℝ) := Classical.epsilon (fun x =>
  x ∈ Icc s t ∧ IsMinOn f (Icc s t) x)

def maxTime (s t : ℝ) (f : ℝ → ℝ) := Classical.epsilon (fun x =>
  x ∈ Icc s t ∧ IsMaxOn f (Icc s t) x)

theorem min_spec (ht : s ≤ t) {f : ℝ → ℝ} (hf : Continuous f) :
    minTime s t f ∈ Icc s t ∧ IsMinOn f (Icc s t) (minTime s t f) :=
  Classical.epsilon_spec (isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ht) hf.continuousOn)

theorem max_spec (ht : s ≤ t) {f : ℝ → ℝ} (hf : Continuous f) :
    maxTime s t f ∈ Icc s t ∧ IsMaxOn f (Icc s t) (maxTime s t f) :=
  Classical.epsilon_spec (isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht) hf.continuousOn)

def dTime (w : Sample e) (s t : ℝ) (d : ℝ → ℝ) (i : Fin e.rows) :=
  minTime s t (fun x => d (rowValue e i x w))

def zTime (w : Sample e) (s t : ℝ) (z : ℝ → ℝ) (j : Fin e.cols) :=
  maxTime s t (fun x => z (X e j x w))

theorem d_spec (w : Sample e) (ht : s ≤ t) (hd : Continuous d) (i : Fin e.rows) :
    dTime e w s t d i ∈ Icc s t ∧ ∀ x ∈ Icc s t,
      d (rowValue e i (dTime e w s t d i) w) ≤ d (rowValue e i x w) := by
  have h := min_spec ht (hd.comp (row_cont e i w))
  exact ⟨h.1,fun _ hx => h.2 hx⟩

theorem z_spec (w : Sample e) (ht : s ≤ t) (hz : Continuous z) (j : Fin e.cols) :
    zTime e w s t z j ∈ Icc s t ∧ ∀ x ∈ Icc s t,
      z (X e j x w) ≤ z (X e j (zTime e w s t z j) w) := by
  have h := max_spec ht (hz.comp (continuous e w j))
  exact ⟨h.1,fun _ hx => h.2 hx⟩

def block (w : Sample e) (s t : ℝ) (l d z : ℝ → ℝ) :
    Block (Fin e.rows) (Fin e.cols) ℝ where
  μ := volume.restrict (Ioo s t)
  finite := by infer_instance
  p := s
  t := meanSize e s
  A := Y e s w
  x := output e s w
  Y u := Y e u w
  X u := output e u w
  V := V e w
  l i := l (rowValue e i s w)
  d i := d (rowValue e i (dTime e w s t d i) w)
  z j := z (X e j (zTime e w s t z j) w)
  e u i := d (rowValue e i u w)
  Z u j := z (X e j u w)

end RegularCapacity.GaussianPath
end

/-!
# Exact mass, length and integrability of a tested block
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open Obstruction Matrix Spectral Endpoint
open scoped Real
universe u
variable (e : Experiment.{u}) {s t D : ℝ}
variable {d z : ℝ → ℝ}

theorem block_p (ht : s ≤ t) (w : Sample e) (l d z : ℝ → ℝ) :
    (block e w s t l d z).P = t-s := by
  simp only [Block.P,block,Measure.real,Measure.restrict_apply_univ,Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ht)]

theorem block_t (hs : 0 ≤ s) (hr : t ≤ 1) (w : Sample e) (l d z : ℝ → ℝ) :
    (block e w s t l d z).T e.n = colMass e s t w/e.n := by
  rw [colMass_trace e hs hr]
  rfl

theorem row_integrableOn (hs : 0 ≤ s) (hr : t ≤ 1) (w : Sample e)
    (hd : RowAdmissible d) (i : Fin e.rows) :
    IntegrableOn (fun u => d (rowValue e i u w)*rowVol e i u w) (Ioo s t) := by
  obtain ⟨C,hC,h⟩ := row_bounded hd
  exact ((row_time e i w).mono_set (Ito.relative hs hr)).bdd_mul
    (hd.1.comp (row_cont e i w)).aestronglyMeasurable (c := C)
    (.of_forall fun u => by rw [Real.norm_of_nonneg (h _).1]; exact (h _).2)

theorem col_integrableOn (hs : 0 ≤ s) (hr : t ≤ 1) (w : Sample e)
    (hz : ColumnAdmissible z) (j : Fin e.cols) :
    IntegrableOn (fun u => colVol e j u w / z (X e j u w)) (Ioo s t) := by
  obtain ⟨hz,c,hc,C,h⟩ := hz
  have hg : Measurable (fun u => (z (X e j u w))⁻¹) :=
    (hz.comp (continuous e w j)).measurable.inv
  simp only [div_eq_mul_inv]
  exact ((col_time e j w).mono_set (Ito.relative hs hr)).mul_bdd
    hg.aestronglyMeasurable (c := c⁻¹) (.of_forall fun u => by
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (hc.le.trans (h _).1))]
      exact inv_anti₀ hc (h _).1)

theorem weighted_integrable (hs : 0 ≤ s) (hr : t ≤ 1) (w : Sample e)
    (hd : RowAdmissible d) :
    IntegrableOn (fun u => weightedRows e.n (fun i => d (rowValue e i u w))
      (Y e u w) (V e w u) (output e u w)) (Ioo s t) :=
  (integrable_finsetSum Finset.univ (fun i _ => row_integrableOn e hs hr w hd i)).div_const _

theorem reciprocal_integrable (hs : 0 ≤ s) (hr : t ≤ 1) (w : Sample e)
    (hz : ColumnAdmissible z) :
    IntegrableOn (fun u => avg e.n (fun j => energy (V e w u j)/z (X e j u w))) (Ioo s t) :=
  (integrable_finsetSum Finset.univ (fun j _ => col_integrableOn e hs hr w hz j)).div_const _

theorem energy_neg {ι : Type*} [Fintype ι] (x : ι → ℝ) : energy (-x) = energy x := by
  simp only [energy,Pi.neg_apply,neg_sq]

theorem bound_neg {ι κ : Type*} [Fintype ι] [Fintype κ] {A : Matrix ι κ ℝ}
    (h : Bound A D) : Bound (-A) D := by
  intro x
  rw [neg_mulVec,energy_neg]
  exact h x

end RegularCapacity.GaussianPath
end

/-!
# Uniform controls for the matrix inequality, including adaptive weights
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open Obstruction Matrix Spectral Endpoint
open scoped Real
universe u
variable (e : Experiment.{u}) {s t D : ℝ}
variable {d z : ℝ → ℝ}
variable {k j : ℕ} {w : Sample e} {K δ c : ℝ}

def meshBlock (w : Sample e) (k j : ℕ) (l d z : ℝ → ℝ) :=
  block e w (times e k j) (times e k (j+1)) l d z

theorem trace_short (h : clocksGood e k w) (hj : j < count k) :
    colMass e (times e k j) (times e k (j+1)) w/e.n ≤ 5*meshWidth k := by
  obtain ⟨hs,ht,hr⟩ := (times_partition e k).bounds hj
  have hh := (abs_le.mp (interval_uniform e h hs ht hr)).2
  unfold massError at hh
  linarith only [hh,(times_delta e k j).2]

theorem mesh_mass (h : clocksGood e k w) (hj : j < count k) (l d z : ℝ → ℝ) :
    (meshBlock e w k j l d z).mass e.n ≤ 6*meshWidth k := by
  obtain ⟨hs,ht,hr⟩ := (times_partition e k).bounds hj
  rw [Block.mass,meshBlock,block_p e ht,block_t e hs hr]
  linarith only [trace_short e h hj,(times_delta e k j).1]

theorem mesh_controls (h : clocksGood e k w) (hy : matrixGood e K k w) (hj : j < count k)
    (hc : c ≤ times e k j) (l : ℝ → ℝ)
    (hd : RowAdmissible d) (hD : ∀ x, d x ∈ Icc 0 D) (hz : ColumnAdmissible z)
    (h₁ : 5*meshWidth k ≤ δ) (h₂ : meshWidth k*K ≤ δ^2) (h₃ : 2*meshWidth k ≤ δ^2) :
    (meshBlock e w k j l d z).Controls e.n c D K 1 δ := by
  obtain ⟨hs,ht,hr⟩ := (times_partition e k).bounds hj
  refine ⟨hc,?_,?_,?_,(restricted e w (Measure.restrict_mono (Ito.relative hs hr) le_rfl)).1,
    fun _ => hD _,fun _ => col_positive hz _,?_,?_,hy.2.1 _ ⟨hs,ht.trans hr⟩,
    (mag_range e _ w).2,?_,?_,weighted_integrable e hs hr w hd,reciprocal_integrable e hs hr w hz⟩
  · rw [meshBlock,block_p e ht]
    exact (sub_le_self _ hs).trans hr
  · rw [meshBlock,block_t e hs hr]
    exact (trace_short e h hj).trans h₁
  · have he := (abs_le.mp (h j (Finset.mem_range.mpr (Nat.lt_succ_of_lt hj))).1).1
    unfold centeredSize at he
    change meanSize e (times e k j)-magnitude e (times e k j) w ≤ δ
    linarith only [he,h₁,width_pos k]
  · filter_upwards [ae_restrict_mem (measurableSet_Ioo (a := times e k j)
      (b := times e k (j+1)))] with x hx
    exact fun i => (d_spec e w ht hd.1 i).2 _ (Ioo_subset_Icc_self hx)
  · filter_upwards [ae_restrict_mem (measurableSet_Ioo (a := times e k j)
      (b := times e k (j+1)))] with x hx
    exact fun j => ⟨col_positive hz _,(z_spec e w ht hz.1 j).2 _ (Ioo_subset_Icc_self hx)⟩
  · filter_upwards [ae_restrict_mem (measurableSet_Ioo (a := times e k j)
      (b := times e k (j+1)))] with x hx
    have hh := bound_neg ((hy.2.2 j (Finset.mem_range.mpr hj) x (Ioo_subset_Icc_self hx)).mono h₂)
    rw [neg_sub] at hh
    exact hh
  · filter_upwards [ae_restrict_mem (measurableSet_Ioo (a := times e k j)
      (b := times e k (j+1)))] with x hx
    have hh := (block_move e h hj (Ioo_subset_Icc_self hx)).trans h₃
    rw [distanceSq,← energy_neg,neg_sub] at hh
    exact hh

end RegularCapacity.GaussianPath
end
