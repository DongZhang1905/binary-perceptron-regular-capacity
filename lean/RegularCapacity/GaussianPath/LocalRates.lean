import RegularCapacity.GaussianPath.Synchronized

/-!
# The spectral inequality on any shrinking sequence of interior blocks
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

def Joint (E : ℕ → Experiment.{u}) (ω : ∀ i, Sample (E i)) : Prop :=
  PartitionBound.{0,0,0} (fun i s => Y (E i) s (ω i)) (fun i => (E i).n)

structure Shrinks (v : ℕ → ℕ) (x : ℝ) : Prop where
  cell : ∀ k, v k < count k
  left : Tendsto (fun k => node k (v k)) atTop (𝓝 x)

theorem Shrinks.right (hv : Shrinks v x) :
    Tendsto (fun k => node k (v k+1)) atTop (𝓝 x) := by
  simp only [node_succ]
  simpa only [add_zero] using hv.left.add width_zero

theorem Synchronized.starts (h : Synchronized a E ω K q p t) (hv : Shrinks v x) :
    Tendsto (fun r : ℕ × ℕ => times (E r.2) r.1 (v r.1)) refineLimit (𝓝 (p x)) :=
  by
    have ht : Tendsto (fun k => p (node k (v k))) atTop (𝓝 (p x)) :=
      (h.pair.phys.lip.continuous.tendsto x).comp hv.left
    apply iterated_limit _ ht
    exact .of_forall fun k => h.phys (node k (v k))

theorem Synchronized.square_scale (h : Synchronized a E ω K q p t) :
    Tendsto (fun i => (E i).L^2/(E i).n) atTop (𝓝 0) := by
  have hh := h.regime.slow.pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at hh
  exact hh.congr fun i => by rw [Experiment.ratio,div_pow,Real.sq_sqrt (E i).n_pos.le]

def tested (E : ℕ → Experiment.{u}) (ω : ∀ i, Sample (E i))
    (v : ℕ → ℕ) (l d z : ℝ → ℝ) (r : ℕ × ℕ) :=
  meshBlock (E r.2) (ω r.2) r.1 (v r.1) l d z

theorem Synchronized.rate (h : Synchronized a E ω K q p t)
    (hj : Joint E ω) (hv : Shrinks v x) (hx : 0 < p x)
    (l : ℝ → ℝ) {d z : ℝ → ℝ} (hd : RowAdmissible d) (hz : ColumnAdmissible z)
    {y : ℝ} (ht : Tendsto (fun r : ℕ × ℕ =>
      (tested E ω v l d z r).test (E r.2).n / meshWidth r.1) refineLimit (𝓝 y)) : y ≤ 0 := by
  obtain ⟨D,hD,hd'⟩ := row_bounded hd
  let b := fun k (_ : Unit) i => tested E ω v l d z (k,i)
  apply hj (H := fun _ => Unit) (S := ℝ)
    (ν := fun _ => volume.restrict (Ioo (0:ℝ) 1)) (V := fun i => V (E i) (ω i))
    (b := b) (w := fun k _ => (meshWidth k)⁻¹) (C := 6)
    (ρ := fun i => (E i).L^2) (half_pos hx) hD h.bound zero_le_one
    (fun k _ => inv_nonneg.mpr (width_pos k).le) _ _ _ _ h.square_scale
  · simpa only [b,Fintype.sum_unique,← div_eq_inv_mul] using ht
  · refine eventually_curry_iff.mpr (.of_forall fun k => ?_)
    filter_upwards [h.clocks k] with i hi
    rw [Fintype.sum_unique,← div_eq_inv_mul]
    exact (div_le_iff₀ (width_pos k)).mpr (mesh_mass (E i) hi (hv.cell k) l d z)
  · intro δ hδ
    have h₁ := width_zero.const_mul 5
    have h₂ := width_zero.mul_const K
    have h₃ := width_zero.const_mul 2
    rw [mul_zero] at h₁ h₃
    rw [zero_mul] at h₂
    have hs := (h.starts hv).eventually_const_lt (half_lt_self hx)
    have he : 0 < δ^2 := sq_pos_of_pos hδ
    apply eventually_curry_iff.mpr
    filter_upwards [eventually_curry_iff.mp hs,h₁.eventually_le_const hδ,
      h₂.eventually_le_const he,h₃.eventually_le_const he] with k hk hk₁ hk₂ hk₃
    filter_upwards [h.clocks k,h.design k,hk] with i hi hY hp
    exact fun _ => mesh_controls _ hi hY (hv.cell k) hp.le l hd hd' hz hk₁ hk₂ hk₃
  · exact .of_forall fun r _ => by
      obtain ⟨hs,ht',hr⟩ := (times_partition (E r.2) r.1).bounds (hv.cell r.1)
      exact ⟨Measure.restrict_mono (Ito.relative hs hr) le_rfl,rfl,ht'.trans hr,rfl⟩
  · exact .of_forall fun i =>
      ⟨(restricted (E i) (ω i) le_rfl).1,sq_nonneg _,(restricted (E i) (ω i) le_rfl).2⟩

end RegularCapacity.GaussianPath
end

/-!
# One sample sequence with the spectral inequality along every subsequence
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
open ProbabilityTheory Remaining
variable {X : ℕ → Experiment.{u}}

theorem path_joint_events (hr : Regime Gaussian.design a X) :
    ∃ G, HighProbability (fun i => law (X i)) G ∧ ∀ (r : ℕ → ℕ), Tendsto r atTop atTop →
      ∀ ω : ∀ i, Sample (X (r i)), (∀ᶠ i in atTop, ω i ∈ G (r i)) → PartitionBound.{0,0,0}
        (fun i s => Y (X (r i)) s (ω i)) (fun i => (X (r i)).n) := by
  let R := max 1 (a+1)
  have hr₁ : 1 ≤ R := le_max_left _ _
  have haR : a < R := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  have hm : ∀ᶠ i in atTop, (Fintype.card (Fin (X i).rows):ℝ)/(X i).n ≤ R := by
    filter_upwards [hr.aspect.eventually (gt_mem_nhds haR)] with i hi
    rw [(X i).card_m]
    exact hi.le
  apply brownian_partition_events.{0,0,0,0,0}
    (Y := fun i => Y (X i)) (M := Gordon.ceiling R 1)
    (ν := fun i => stdGaussian (Gordon.Space (Fin (X i).rows) (Fin (X i).cols)))
    (g := fun i => Gordon.g (X i).n) (h := fun i => Gordon.h (X i).n)
    (Gaussian.tail_rates (zero_lt_one.trans_le hr₁) zero_lt_one)
    hr.grows (Eventually.of_forall fun i => (X i).card_n)
    (hm.mono fun _ h => h.trans (le_max_left _ _))
    (Eventually.of_forall fun i => Motion.motion Canonical.observations (X i).n)
    (hm.mono fun i hi t ht => Gordon.inputs (Motion.entries Canonical.observations (X i).n_pos ht.1)
      (X i).n_pos hr₁ zero_lt_one (X i).card_n hi)


def Stable (E : ℕ → Experiment.{u}) (ω : ∀ i, Sample (E i)) : Prop :=
  ∀ r : ℕ → ℕ, Tendsto r atTop atTop → Joint (E ∘ r) (fun i => ω (r i))

theorem Stable.subseq (h : Stable E ω) {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) :
    Stable (E ∘ r) (fun i => ω (r i)) :=
  fun s hs => h (r ∘ s) (hr.comp hs)

theorem Stable.joint (h : Stable E ω) : Joint E ω := h id tendsto_id

theorem joint_selection (ha : 0 < a) (hr : Regime Gaussian.design a E)
    (hc : Small (fun i => (E i).μ) (fun i => (E i).clippedCost)) (q : ℕ → Probe) :
    ∃ (ω : ∀ i, Sample (E i)) (K : ℝ), Selected a E ω K q ∧ Stable E ω := by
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
  obtain ⟨F,hF,hj⟩ := path_joint_events hr
  obtain ⟨A,hA,ht⟩ := terminal_events ha hr hc
  obtain ⟨B,hB,hb⟩ := diagonal_events hd
  obtain ⟨C,_,hC,hc'⟩ := mesh_events (swings_summable (max 1 (a+1))) (swings_risk hr)
    (ε := 1/2) (by norm_num)
  obtain ⟨ω,hw⟩ := choose_positive (E := C) (μ := fun i => law (E i))
    (by norm_num : (0:ℝ) < 1-1/2) (.of_forall hC)
    (intersection hF (intersection hA hB))
  have hD (k) : ∀ᶠ i in atTop, D k i (ω i) := by
    filter_upwards [hw,hb k] with i hi he
    exact he _ hi.1.2.2
  obtain ⟨hs,hv⟩ := ht ω (hw.mono fun _ h => h.1.2.1)
  refine ⟨ω,K,⟨ha,hr,hK,?_,fun k => (hD k).mono fun _ h => h.1,
    fun k => (hD k).mono fun _ h => h.2.1,
    fun k => hg k ω ((hD k).mono fun _ h => h.2.2.1),
    fun k => hh k ω ((hD k).mono fun _ h => h.2.2.2),vanishes hr ω,hs,hv⟩,
    fun r ht' => hj r ht' _ (ht'.eventually (hw.mono fun _ h => h.1.1))⟩
  filter_upwards [hc'] with k hk
  filter_upwards [hw,hk] with i hi he
  exact he _ hi.2

end RegularCapacity.GaussianPath
end

/-!
# Clock cells and summable spatial averages
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open LimitClock Endpoint
variable {v : ℕ → ℕ} {x : ℝ}

structure Covers (v : ℕ → ℕ) (x : ℝ) : Prop where
  cell : ∀ k, v k < count k
  mem : ∀ k, x ∈ Icc (node k (v k)) (node k (v k+1))

theorem cells_cover (hx : x ∈ Icc (0:ℝ) 2) : ∃ v, Covers v x := by
  have hh (k : ℕ) : ∃ j < count k, x ∈ Icc (node k j) (node k (j+1)) := by
    let S := (Finset.range (count k)).filter fun i => node k i ≤ x
    have hS : S.Nonempty :=
      ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (count_pos k),(node_zero k).le.trans hx.1⟩⟩
    obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image S id hS
    obtain ⟨hj,hj'⟩ := Finset.mem_filter.mp hj
    have hu := Finset.mem_range.mp hj
    refine ⟨j,hu,hj',?_⟩
    rcases (Nat.succ_le_of_lt hu).eq_or_lt with he|he
    · change j+1 = count k at he
      rw [he,node_end]
      exact hx.2
    by_contra! h
    exact (Nat.lt_succ_self j).not_ge (hmax _ (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr he,h.le⟩))
  choose v hv hv' using hh
  exact ⟨v,hv,hv'⟩

theorem Covers.shrinks (hv : Covers v x) : Shrinks v x := by
  refine ⟨hv.cell,tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun k => dist_nonneg)
    (fun k => ?_) width_zero)⟩
  have hh := (hv.mem k).2
  rw [node_succ] at hh
  rw [dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (hv.mem k).1)]
  linarith only [hh]

def envelope (a : ℕ → ℕ → ℝ) (k : ℕ) (x : ℝ) :=
  ∑ j ∈ Finset.range (count k),
    (Icc (node k j) (node k (j+1))).indicator (fun _ => a k j) x

variable {b : ℕ → ℕ → ℝ}

theorem envelope_pos (hb : ∀ k j, 0 ≤ b k j) (k : ℕ) (x : ℝ) :
    0 ≤ envelope b k x :=
  Finset.sum_nonneg fun j _ => indicator_nonneg (fun _ _ => hb k j) _

theorem Covers.le_envelope (hv : Covers v x) (hb : ∀ k j, 0 ≤ b k j) (k : ℕ) :
    b k (v k) ≤ envelope b k x := by
  unfold envelope
  have he := Finset.single_le_sum (f := fun j =>
      (Icc (node k j) (node k (j+1))).indicator (fun _ => b k j) x)
    (fun j _ => indicator_nonneg (fun _ _ => hb k j) _)
    (Finset.mem_range.mpr (hv.cell k))
  rwa [indicator_of_mem (hv.mem k)] at he

theorem envelope_int (b : ℕ → ℕ → ℝ) (k : ℕ) :
    Integrable (envelope b k) ∧
    ∫ x, envelope b k x = meshWidth k * ∑ j ∈ Finset.range (count k), b k j := by
  let f := fun j => (Icc (node k j) (node k (j+1))).indicator (fun _ => b k j)
  have hi (j) : Integrable (f j) :=
    (integrableOn_const (C := b k j) measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  refine ⟨integrable_finsetSum _ (fun j _ => hi j),?_⟩
  unfold envelope
  rw [integral_finsetSum _ (fun j _ => hi j),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_indicator measurableSet_Icc,setIntegral_const,Measure.real,Real.volume_Icc,
    node_succ,add_sub_cancel_left,ENNReal.toReal_ofReal (width_pos k).le,smul_eq_mul]

theorem sum_average : Summable (fun k => 2*(meshWidth k*swingLimit k)) := by
  have h := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 2⁻¹)
      (by norm_num : (2:ℝ)⁻¹ < 1)).mul_left 4
  refine h.congr fun k => ?_
  simp only [meshWidth,count,Nat.cast_pow,Nat.cast_ofNat,swingLimit,inv_pow,
    show (4:ℝ) = 2^2 by norm_num]
  rw [← pow_mul,mul_comm 2 k,pow_mul]
  field_simp

end RegularCapacity.GaussianPath
end

/-!
# From summable spatial averages to a common almost-everywhere bound
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open LimitClock Endpoint
variable {v : ℕ → ℕ} {x : ℝ}
open scoped ENNReal

theorem ae_vanish {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {f : ℕ → S → ℝ} (hi : ∀ k, Integrable (f k) μ)
    (hs : Summable (fun k => ∫ x, ‖f k x‖ ∂μ)) :
    ∀ᵐ x ∂μ, Tendsto (fun k => f k x) atTop (𝓝 0) := by
  have hm (k) := (hi k).aemeasurable.eNorm
  have ht : ∀ᵐ x ∂μ, (∑' k, ‖f k x‖ₑ) < ⊤ := by
    apply ae_lt_top' (AEMeasurable.tsum hm)
    rw [lintegral_tsum hm]
    simp_rw [fun k => (ofReal_integral_norm_eq_lintegral_eNorm (hi k)).symm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => integral_nonneg
      (fun _ => norm_nonneg _)) hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ht] with x hx
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (tsum_eNorm_ne_top_iff_summable_norm.mp hx.ne).tendsto_atTop_zero

theorem cell_vanish {b : ℕ → ℕ → ℝ} (hb : ∀ k j, 0 ≤ b k j)
    (hs : ∀ᶠ k in atTop, meshWidth k * (∑ j ∈ Finset.range (count k), b k j) ≤
      2 * (meshWidth k*swingLimit k)) :
    ∀ᵐ x ∂window, ∀ v, Covers v x → Tendsto (fun k => b k (v k)) atTop (𝓝 0) := by
  have hi (k) := (envelope_int b k).1
  have h : Summable (fun k => ∫ x, ‖envelope b k x‖) := by
    refine Summable.of_norm_bounded_eventually sum_average ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hs] with k hk
    rw [Real.norm_of_nonneg (integral_nonneg (fun x => norm_nonneg _))]
    simp_rw [fun x => Real.norm_of_nonneg (envelope_pos hb k x)]
    rwa [(envelope_int b k).2]
  filter_upwards [ae_restrict_of_ae (ae_vanish hi h)] with x hx
  exact fun v hv => squeeze_zero (fun _ => hb _ _) (hv.le_envelope hb) hx

end RegularCapacity.GaussianPath
end

/-!
# A common set of times for the path oscillations and all adaptive tests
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

def cellSwing (E : ℕ → Experiment.{u}) (ω : ∀ i, Sample (E i)) (k j i : ℕ) :=
  combined (E i) (times (E i) k j) (times (E i) k (j+1)) (ω i)

def Calm (E : ℕ → Experiment.{u}) (ω : ∀ i, Sample (E i)) : Prop :=
  ∀ᵐ x ∂window, ∀ v, Covers v x →
    Tendsto (fun r : ℕ × ℕ => cellSwing E ω r.1 (v r.1) r.2) refineLimit (𝓝 0)

theorem diag_compact {I : Type*} [Countable I] {f : ℕ → I → ℝ} {A B : ℝ}
    (h : ∀ n i, f n i ∈ Icc A B) :
    ∃ (r : ℕ → ℕ) (g : I → ℝ), StrictMono r ∧ ∀ i, Tendsto (fun n => f (r n) i) atTop (𝓝 (g i)) := by
  let X : ℕ → I → Icc A B := fun n i => ⟨f n i,h n i⟩
  obtain ⟨z,r,hr,hz⟩ := CompactSpace.tendsto_subseq X
  exact ⟨r,fun i => (z i).val,hr,fun i =>
    (continuous_subtype_val.tendsto (z i)).comp (tendsto_pi_nhds.mp hz i)⟩

theorem unclip {I : Type*} {l : Filter I} {f : I → ℝ}
    (h : Tendsto (fun i => min (f i) 1) l (𝓝 0)) : Tendsto f l (𝓝 0) := by
  refine h.congr' ?_
  filter_upwards [h.eventually_lt_const zero_lt_one] with i hi
  exact min_eq_left (lt_of_not_ge fun he => hi.not_ge (le_min he le_rfl)).le

theorem Selected.calm_subseq (h : Selected a E ω K q) :
    ∃ r, StrictMono r ∧ Calm (E ∘ r) (fun i => ω (r i)) := by
  let f := fun (i : ℕ) (u : ℕ × ℕ) => min (cellSwing E ω u.1 u.2 i) 1
  have hf (i u) : f i u ∈ Icc 0 1 :=
    ⟨le_min (combined_nonneg _ _ _ _) zero_le_one,min_le_right _ _⟩
  obtain ⟨r,g,hr,hg⟩ := diag_compact (f := f) hf
  let b := fun k j => g (k,j)
  have hb (k j) : 0 ≤ b k j := ge_of_tendsto (hg (k,j))
    (.of_forall fun n => (hf _ _).1)
  have hs : ∀ᶠ k in atTop, meshWidth k * (∑ j ∈ Finset.range (count k), b k j) ≤
      2 * (meshWidth k*swingLimit k) := by
    filter_upwards [h.sweep] with k hk
    have ht := (tendsto_finsetSum (Finset.range (count k)) (fun j _ => hg (k,j))).const_mul
      (meshWidth k)
    apply le_of_tendsto ht
    filter_upwards [hr.tendsto_atTop.eventually hk] with i hi
    exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun _ _ =>
      min_le_left _ _)) (width_pos k).le).trans (integrated_oscillation (E (r i)) hi)
  refine ⟨r,hr,?_⟩
  filter_upwards [cell_vanish hb hs] with x hx
  intro v hv
  exact unclip (iterated_limit (.of_forall fun k => hg (k,v k)) (hx v hv))

theorem sub_curry {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) :
    Tendsto (fun u : ℕ × ℕ => (u.1,r u.2)) refineLimit refineLimit := by
  intro s hs
  have hh : ∀ᶠ z in refineLimit, z ∈ s := hs
  have hi : ∀ᶠ k in (atTop : Filter ℕ), ∀ᶠ i in atTop, (k,i) ∈ s :=
    eventually_curry_iff.mp hh
  have hu : ∀ᶠ k in (atTop : Filter ℕ), ∀ᶠ i in atTop, (k,r i) ∈ s :=
    hi.mono fun k hk => hr.eventually hk
  exact eventually_curry_iff.mpr hu

theorem Calm.subseq (h : Calm E ω) {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) :
    Calm (E ∘ r) (fun i => ω (r i)) := by
  unfold Calm at h ⊢
  filter_upwards [h] with x hx
  intro v hv
  have H := (hx v hv).comp (sub_curry hr)
  simpa only [Function.comp_def,cellSwing] using H

end RegularCapacity.GaussianPath
end
