import RegularCapacity.Action.Exclusion
import RegularCapacity.Initialization.Projection
import RegularCapacity.Initialization.Column
import RegularCapacity.SingleSplit.Maximum

/-!
# The information revealed by a finite Brownian grid
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Sampling

open MeasureTheory Filter Topology Set
open ProbabilityTheory Projection Columns Canonical Brownian Action
open scoped Real InnerProductSpace
variable {δ a : ℝ} {k i j : ℕ} {P : Path} {D X Y : Action.L2}

def tick (δ : ℝ) (i : ℕ) : NNReal := ((i:ℝ)*δ).toNNReal

theorem tick_eq (hd : 0 ≤ δ) (i : ℕ) : (tick δ i : ℝ) = i*δ :=
  Real.coe_toNNReal _ (by positivity)

theorem tick_mono (hd : 0 ≤ δ) : Monotone (tick δ) := by
  intro i j hij
  exact Real.toNNReal_mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hd)

theorem tick_step (hd : 0 ≤ δ) (i : ℕ) :
    (tick δ (i+1):ℝ) - tick δ i = δ := by
  rw [tick_eq hd,tick_eq hd,Nat.cast_succ]; ring

def step (δ : ℝ) (i : ℕ) (ω : Paths) : ℝ :=
  Bridge.delta observations (tick δ i) (tick δ (i+1)) ω / √δ

def samples (δ : ℝ) (i : ℕ) (ω : Paths) (j : ℕ) := if j < i then step δ j ω else 0

abbrev discrete (δ : ℝ) (i : ℕ) := Bridge.sees (samples δ i)
abbrev full (δ : ℝ) (i : ℕ) := info observations (tick δ i)

theorem sees_step (h : j < i) (δ : ℝ) : Measurable[discrete δ i] (step δ j) := by
  have he : step δ j = (fun z : ℕ → ℝ => z j) ∘ samples δ i := by
    ext ω; simp [samples,h]
  rw [he]
  exact (measurable_pi_apply j).comp (Bridge.sees_meas _)

theorem read_samples {m : MeasurableSpace Paths}
    (h : ∀ j < i, Measurable[m] (step δ j)) : Measurable[m] (samples δ i) := by
  refine @Measurable.of_eval Paths ℕ _ m _ (samples δ i) fun j => ?_
  by_cases hj : j < i
  · simpa only [samples,ite_eq_left hj] using h j hj
  simp only [samples,ite_eq_right hj]
  exact measurable_const

theorem discrete_mono (δ : ℝ) : Monotone (discrete δ) := by
  intro i j hij
  exact (read_samples (δ := δ) (i := i)
    (fun l hl => sees_step (lt_of_lt_of_le hl hij) δ)).comap_le

theorem discrete_le (hd : 0 ≤ δ) (i : ℕ) : discrete δ i ≤ full δ i := by
  refine (read_samples (δ := δ) (i := i) (m := full δ i) ?_).comap_le
  intro j hj
  exact (Bridge.delta_known observations (tick_mono hd hj.le) (tick_mono hd hj)).div_const _

theorem full_le (δ : ℝ) (i : ℕ) : full δ i ≤ (inferInstance : MeasurableSpace Paths) := info_le observations _

theorem samples_meas (hd : 0 ≤ δ) (i : ℕ) : Measurable (samples δ i) :=
  Measurable.of_comap_le ((discrete_le hd i).trans (full_le δ i))

theorem reads_future (hd : 0 ≤ δ) (i k : ℕ) :
    Measurable[Bridge.sees (fun ω => (samples δ i ω,future observations (tick δ i) ω))]
      (samples δ k) := by
  have h := Bridge.sees_meas (fun ω => (samples δ i ω,future observations (tick δ i) ω))
  apply read_samples
  intro j _
  rcases lt_or_ge j i with hj|hj
  · exact (sees_step hj δ).mono h.fst.comap_le le_rfl
  exact ((Bridge.after_after observations (tick_mono hd hj)
    (tick_mono hd (Nat.le_succ j))).div_const (√δ)).mono h.snd.comap_le le_rfl

end RegularCapacity.Sampling
end

/-!
# Grid projection of a past variable only uses the past part of the grid
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Sampling

open MeasureTheory Filter Topology Set
open ProbabilityTheory Projection Columns Canonical Brownian Action
open scoped Real InnerProductSpace
variable {δ a : ℝ} {k i j : ℕ} {P : Path} {D X Y : Action.L2}

theorem compatibility {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {S T W : Submodule ℝ H} [S.HasOrthogonalProjection] [T.HasOrthogonalProjection]
    [W.HasOrthogonalProjection] (hst : S ≤ T) (hsw : S ≤ W)
    (h : ∀ Y ∈ T, W.starProjection Y ∈ S) (X : H) (hx : X ∈ W) :
    T.starProjection X ∈ S := by
  have he : S.starProjection X = T.starProjection X := by
    symm
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (hst (S.starProjection_apply_mem X))
    intro Y hy
    have hm := W.sub_mem hx (hsw (S.starProjection_apply_mem X))
    calc
      ⟪X-S.starProjection X,Y⟫_ℝ =
          ⟪W.starProjection (X-S.starProjection X),Y⟫_ℝ := by
        rw [Submodule.starProjection_eq_self_iff.mpr hm]
      _ = 0 := by
        rw [Submodule.inner_starProjection_left_eq_right]
        exact Submodule.starProjection_inner_eq_zero _ _ (h Y hy)
  rw [← he]
  exact S.starProjection_apply_mem X

def seen (δ : ℝ) (i : ℕ) : Submodule ℝ Action.L2 := lpMeas ℝ ℝ (discrete δ i) 2 law

def history (δ : ℝ) (i : ℕ) : Submodule ℝ Action.L2 := prior.space (tick δ i)

theorem seen_le (δ : ℝ) (i : ℕ) : discrete δ i ≤ (inferInstance : MeasurableSpace Paths) := by
  apply Measurable.comap_le
  exact read_samples fun _ _ => (Bridge.meas_delta _ _ _).div_const _

instance seen_proj (δ : ℝ) (i : ℕ) : (seen δ i).HasOrthogonalProjection := by
  have : Fact (discrete δ i ≤ (inferInstance : MeasurableSpace Paths)) := ⟨seen_le δ i⟩
  unfold seen
  infer_instance

instance hist_proj (δ : ℝ) (i : ℕ) : (history δ i).HasOrthogonalProjection :=
  prior.project _

theorem seen_mono (δ : ℝ) : Monotone (seen δ) := fun _ _ hij _ h =>
  mem_lpMeas_iff_aestronglyMeasurable.mpr
    ((mem_lpMeas_iff_aestronglyMeasurable.mp h).mono (discrete_mono δ hij))

theorem seen_past (hd : 0 ≤ δ) (i : ℕ) : seen δ i ≤ history δ i := fun _ h =>
  mem_lpMeas_iff_aestronglyMeasurable.mpr
    ((mem_lpMeas_iff_aestronglyMeasurable.mp h).mono (discrete_le hd i))

theorem projected_known (hd : 0 ≤ δ) (i k : ℕ) (X : Action.L2) (hx : X ∈ seen δ k) :
    (history δ i).starProjection X ∈ seen δ i := by
  have hm := (mem_lpMeas_iff_aestronglyMeasurable.mp hx).mono (reads_future hd i k).comap_le
  have hi := (future_indep observations (tick δ i)).symm
  have hz := discrete_le hd i
  unfold full at hz
  rw [info_eq] at hi hz
  have hh := Bridge.reduction (Bridge.hist_is_measurable observations (tick δ i))
    (future_meas observations (tick δ i)) hi (Measurable.of_comap_le hz)
    ((Lp.memLp X).integrable (by norm_num)) hm
  rw [← info_eq] at hh
  exact mem_lpMeas_iff_aestronglyMeasurable.mpr
    (hh.congr ((RegularCapacity.Positive.natural observations).prediction _ X).symm)

theorem compatible (hd : 0 ≤ δ) (hi : i ≤ k) (Y : Action.L2) (hy : Y ∈ history δ i) :
    (seen δ k).starProjection Y ∈ seen δ i :=
  compatibility (seen_mono δ hi) (seen_past hd i) (projected_known hd i k) Y hy

end RegularCapacity.Sampling
end

/-!
# A positive margin from strict load slack, with no change to the tail costs
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Sampling

open MeasureTheory Filter Topology Set
open ProbabilityTheory Projection Columns Canonical Brownian Action
open scoped Real InnerProductSpace
variable {δ a : ℝ} {k i j : ℕ} {P : Path} {D X Y : Action.L2}
open Initialization
variable {b : ℝ}

theorem shift (h : a < Canonical.value) :
    ∃ (P : Path) (D : Action.L2) (b : ℝ), Full P ∧ 0 < b ∧
      Within prior a (capacityAt P.h 0) (capacityAt P.h) D ∧ ∀ᵐ ω ∂law, b ≤ Z ω + D ω := by
  obtain ⟨P,hP,ha'⟩ := (Canonical.natural_iff observations Canonical.maximum.1.1).2 le_rfl
  obtain ⟨D,hD,hc⟩ := Remaining.accept_iff.1 ha'
  have h0 : 0 < ‖D‖^2 := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2)
    (Remaining.correction_lower (RegularCapacity.Positive.standard observations
      (RegularCapacity.Positive.endpoint_ae _)) hD)
  have ht := (mul_lt_mul_of_pos_right h h0).trans_le hc.1
  have hm : Continuous (fun b : ℝ => a*‖D-(-b) • Projection.unit law‖^2) := by fun_prop
  have hh : ∀ᶠ b in 𝓝[>] (0:ℝ), a*‖D-(-b) • Projection.unit law‖^2 < capacityAt P.h 0 :=
    (hm.continuousWithinAt).eventually (gt_mem_nhds (by simpa using ht))
  have hpos : ∀ᶠ b in 𝓝[>] (0:ℝ), 0 < b := self_mem_nhdsWithin
  obtain ⟨b,hb,he⟩ := (hpos.and hh).exists
  refine ⟨P,D-(-b) • Projection.unit law,b,hP,hb,⟨he.le,?_⟩,?_⟩
  · intro r hr
    have hk : Projection.unit law ∈ prior.space r :=
      mem_lpMeas_iff_aestronglyMeasurable.mpr (aestronglyMeasurable_const.congr
        (Lp.coeFn_const 2 law (1:ℝ)).symm)
    rw [residual_shift hk]
    exact (mul_le_mul_of_nonneg_right h.le (sq_nonneg _)).trans (hc.2 r hr)
  filter_upwards [hD,Lp.coeFn_sub D ((-b) • Projection.unit law),
    Lp.coeFn_smul (-b) (Projection.unit law), Lp.coeFn_const 2 law (1:ℝ)] with ω hd hs hm' hu
  change Projection.unit law ω = 1 at hu
  simp only [hs,Pi.sub_apply,hm',Pi.smul_apply,smul_eq_mul,hu,mul_one]
  change 0 ≤ Z ω+D ω at hd
  linarith only [hd]

def cell (P : Path) (δ : ℝ) (i : ℕ) :=
  Retiming.spent P (tick δ i) (tick δ (i+1))

def Uniform (δ : ℝ) (k : ℕ) := 0 < δ ∧ (k:ℝ)*δ = 1

theorem Uniform.last (hd : Uniform δ k) : tick δ k = 1 := by
  apply NNReal.eq
  rw [tick_eq hd.1.le,hd.2,NNReal.coe_one]

theorem Uniform.range (hd : Uniform δ k) (hi : i ≤ k) :
    (tick δ i : ℝ) ∈ Icc (0:ℝ) 1 :=
  ⟨NNReal.coe_nonneg _,(NNReal.coe_le_coe.mpr ((tick_mono hd.1.le hi).trans_eq hd.last)).trans_eq
    NNReal.coe_one⟩

theorem Uniform.total_eq (h : Uniform δ k) (P : Path) (hi : i ≤ k) :
    total (cell P δ) i = capacityAt P.h 0-capacityAt P.h (tick δ i) := by
  induction i with
  | zero => simp [total,tick]
  | succ i ih =>
    rw [total_succ,ih (Nat.le_of_succ_le hi),cell,Retiming.split_at P
      (NNReal.coe_le_coe.mpr (tick_mono h.1.le (Nat.le_succ i))) (h.range hi).2]
    ring

theorem Uniform.tail (h : Uniform δ k) (P : Path) (hi : i ≤ k) :
    capacityAt P.h (tick δ i) = total (cell P δ) k-total (cell P δ) i := by
  have he : capacityAt P.h 1 = 0 := by simp [capacityAt]
  rw [h.total_eq P le_rfl,h.total_eq P hi,h.last,NNReal.coe_one,he]
  ring

end RegularCapacity.Sampling
end

/-!
# Column affinity integrals and delayed row energy on an actual Brownian grid
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Sampling

open MeasureTheory Filter Topology Set
open ProbabilityTheory Projection Columns Canonical Brownian Action
open scoped Real InnerProductSpace
variable {δ a : ℝ} {k i j : ℕ} {P : Path} {D X Y : Action.L2}
open Initialization
variable {b : ℝ}

theorem Uniform.weights (h : Uniform δ k) (P : Path) (i : ℕ) :
    cell P δ i ∈ Icc (0:ℝ) δ := by
  have ht := NNReal.coe_le_coe.mpr (tick_mono h.1.le (Nat.le_succ i))
  exact ⟨integral_nonneg fun _ => sq_nonneg _,(Retiming.spent_le P ht).trans_eq
    (tick_step h.1.le i)⟩

theorem Uniform.total (h : Uniform δ k) (P : Path) :
    Initialization.total (cell P δ) k = capacityAt P.h 0 := by
  rw [h.total_eq P le_rfl,h.last,NNReal.coe_one]
  simp [capacityAt]

theorem Uniform.grid (h : Uniform δ k) (ha : 0 ≤ a)
    (hw : Within prior a (capacityAt P.h 0) (capacityAt P.h) D) :
    Grid (seen δ) (history δ) (√a • D) (cell P δ) k δ := by
  refine ⟨h.1.le,fun i _ => h.weights P i,fun _ _ hij _ => seen_mono δ hij,
    fun i _ => seen_past h.1.le i,fun _ hi => compatible h.1.le hi.le,?_,?_⟩
  · rw [sq_scaled,Real.sq_sqrt ha,h.total P]
    exact hw.1
  intro i hi
  rw [map_smul,← smul_sub,sq_scaled,Real.sq_sqrt ha,← h.tail P hi.le]
  exact hw.2 _ (h.range hi.le)

theorem Uniform.projected (h : Uniform δ k) (ha : 0 ≤ a)
    (hw : Within prior a (capacityAt P.h 0) (capacityAt P.h) D) :
    Budget (energy (seen δ) (√a • D)) (cell P δ) k δ :=
  (h.grid ha hw).projected_budget

theorem step_sum (hd : 0 < δ) (i : ℕ) (ω : Paths) :
    ∑ j ∈ Finset.range i, √δ * step δ j ω =
      obs observations (tick δ i) ω-obs observations 0 ω := by
  induction i with
  | zero => simp [tick]
  | succ i ih =>
    rw [Finset.sum_range_succ,ih,step,mul_div_cancel₀ _ (Real.sqrt_pos.mpr hd).ne']
    simp only [Bridge.delta,Pi.sub_apply]
    ring

theorem Uniform.endpoint (h : Uniform δ k) :
    ⇑Z =ᵐ[law] fun ω => ∑ i ∈ Finset.range k, √δ * step δ i ω := by
  filter_upwards [RegularCapacity.Positive.endpoint_ae observations,obs_eq observations 1,
    (motion observations).eval_zero_ae_eq_zero] with ω he he' h0
  rw [step_sum h.1,h.last,Z,he,he',h0,sub_zero]

theorem Uniform.known (h : Uniform δ k) : Z ∈ seen δ k := by
  apply mem_lpMeas_iff_aestronglyMeasurable.mpr
  refine ⟨_,?_,h.endpoint⟩
  apply Measurable.stronglyMeasurable
  exact Finset.measurable_fun_sum _ fun i hi =>
    measurable_const.mul (sees_step (Finset.mem_range.mp hi) _)

end RegularCapacity.Sampling
end

/-!
# Projection preserves a fixed positive terminal margin
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Sampling

open MeasureTheory Filter Topology Set
open ProbabilityTheory Projection Columns Canonical Brownian Action
open scoped Real InnerProductSpace
variable {δ a : ℝ} {k i j : ℕ} {P : Path} {D X Y : Action.L2}
open Initialization
variable {b : ℝ}

theorem sample_eq (δ : ℝ) (k : ℕ) (D : Action.L2) :
    ⇑(sampled (seen δ) D k) =ᵐ[law] law[D | discrete δ k] := by
  have he := MemLp.condExpL2_ae_eq_condExp (𝕜 := ℝ) (seen_le δ k) (Lp.memLp D)
  have ht : (Lp.memLp D).toLp _ = D := Lp.ext (Lp.memLp D).coeFn_toLp
  rw [ht] at he
  exact he

theorem projected_floor (h : Uniform δ k) (hf : ∀ᵐ ω ∂law, b ≤ Z ω + D ω) :
    ∀ᵐ ω ∂law, b ≤ Z ω + sampled (seen δ) D k ω := by
  have hi := (Lp.memLp (Z+D)).integrable (by norm_num : (1:ENNReal) ≤ 2)
  have hle : (fun _ => b) ≤ᵐ[law] ⇑(Z+D) := by
    filter_upwards [hf,Lp.coeFn_add Z D] with ω hh he
    exact hh.trans_eq he.symm
  have he := condExp_mono (m := discrete δ k) (integrable_const b) hi hle
  rw [condExp_const (seen_le δ k)] at he
  have hs : sampled (seen δ) (Z+D) k = Z + sampled (seen δ) D k := by
    unfold sampled
    rw [map_add,Submodule.starProjection_eq_self_iff.mpr h.known]
  have ha := sample_eq δ k (Z+D)
  rw [hs] at ha
  filter_upwards [he,ha,Lp.coeFn_add Z (sampled (seen δ) D k)] with ω hh he' e
  exact hh.trans_eq (he'.symm.trans e)

theorem scaled_floor (h : Uniform δ k) (hf : ∀ᵐ ω ∂law, b ≤ Z ω + D ω) (a : ℝ) :
    ∀ᵐ ω ∂law, √a*b ≤ √a*Z ω + sampled (seen δ) (√a • D) k ω := by
  have he : sampled (seen δ) (√a • D) k = √a • sampled (seen δ) D k :=
    map_smul _ _ _
  rw [he]
  filter_upwards [projected_floor h hf,Lp.coeFn_smul (√a) (sampled (seen δ) D k)] with ω hb e
  rw [e,Pi.smul_apply,smul_eq_mul,← mul_add]
  exact mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg a)

end RegularCapacity.Sampling
end
