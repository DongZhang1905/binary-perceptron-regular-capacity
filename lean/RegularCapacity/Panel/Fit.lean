import RegularCapacity.Panel.Grid
import RegularCapacity.Warp.Sign
import RegularCapacity.Pulse.Continuity

/-!
# Matching the target speed by two cellwise changes of time
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Panel

open MeasureTheory Filter Topology Set
open ScalarClock
open Warp (Clock)
open Noise (Space)
open Sampling (Uniform tick)
variable {k i j : ℕ} {δ ε s t : ℝ}
variable (hd : Uniform δ k) {u v : ℝ → ℝ}
variable (he : 0 < ε)
include hd he

theorem preserves (u : Space) (l : Fin k) :
    ∀ᵐ t ∂timeMeasure, (clock hd he u).time t ∈ cell δ l ↔ t ∈ cell δ l := by
  let C := clock hd he u
  filter_upwards [positive hd he u,C.sides (edge δ l),C.sides (edge δ (l.val+1))]
    with t hp ha hb
  have h₁ := ha hp
  have h₂ := hb hp
  rw [show C.time (edge δ l) = _ from fixed hd he u l.isLt.le] at h₁
  rw [show C.time (edge δ (l.val+1)) = _ from fixed hd he u l.isLt] at h₂
  exact and_congr (by simp only [← not_le];exact not_congr h₁) h₂

theorem flatten (u w : Space) (hw : (clock hd he u).embed w = u) (l : Fin k) :
    ∀ᵐ t ∂timeMeasure, t ∈ cell δ l → w t ^ 2 ≤ rate δ ε u l := by
  let C := clock hd he u
  apply C.reflect
  · simp only [imp_iff_not_or]
    exact (measurable δ _).compl.union
      (measurableSet_le ((Lp.stronglyMeasurable w).measurable.pow_const 2) measurable_const)
  filter_upwards [preserves hd he u l,C.embed_ae w] with t ht hw'
  intro hp h
  have hv : C.d t * rate δ ε u l = u t ^ 2 + ε := move_value hd he u l (ht.mp h)
  have hu : u t = C.rescale w t := (congrArg (fun z : Space => z t) hw.symm).trans hw'
  apply le_of_mul_le_mul_left _ hp
  rw [hv,← C.rescale_sq,← hu]
  exact le_add_of_nonneg_right he.le

theorem transport_sq (u v w : Space) (hw : (clock hd he u).embed w = u)
    (hc : ∀ i : Fin k, energy δ u i ≤ energy δ v i) :
    ∀ᵐ t ∂timeMeasure, ((clock hd he v).embed w t)^2 ≤ v t ^ 2 + ε := by
  let C := clock hd he v
  filter_upwards [ae_restrict_mem measurableSet_Ioc,C.embed_ae w,
    ae_all_iff.mpr (preserves hd he v),
    ae_all_iff.mpr (fun i : Fin k => C.pull (R := fun t => t ∈ cell δ i.val → w t ^ 2 ≤ rate δ ε u i.val)
      (flatten hd he u w hw i))] with t ht hv hs hf
  obtain ⟨i,hi⟩ := piece hd ht
  change (C.embed w t)^2 ≤ _
  rw [hv,C.rescale_sq,← move_value hd he v i hi]
  rcases (C.nonneg t).eq_or_lt with h|h
  · change C.d t * _ ≤ C.d t * _
    rw [← h,zero_mul,zero_mul]
  refine mul_le_mul_of_nonneg_left ((hf i h ((hs i).mpr hi)).trans ?_) h.le
  exact add_le_add (div_le_div_of_nonneg_right (hc i) hd.1.le) le_rfl

omit hd in
theorem positive_part {x y : ℝ} (hy : 0 ≤ y) (h : x^2 ≤ y^2 + ε) :
    (max (x-y) 0)^2 ≤ ε := by
  rcases le_total (x-y) 0 with hx|hx
  · rw [max_eq_right hx,zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact he.le
  rw [max_eq_left hx]
  nlinarith only [h,mul_nonneg hy hx]

theorem fit (u v w : Space) (hw : (clock hd he v).embed w = Warp.flip v v)
    (hc : ∀ i : Fin k, energy δ u i ≤ energy δ v i) :
    Warp.error u ((clock hd he u).embed w) ≤ ε := by
  let B := clock hd he u
  let C := clock hd he v
  obtain ⟨f,hf⟩ := B.onto_embed (positive hd he u) u
  have hh := transport_sq hd he u v f hf hc
  have h : Warp.error u (B.embed w) = Warp.error (C.embed f) (Warp.flip v v) :=
    (congrArg (fun x : Space => Warp.error x (B.embed w)) hf.symm).trans
      ((Slide.same_error B f w).trans ((Slide.same_error C f w).symm.trans
        (congrArg (fun x : Space => Warp.error (C.embed f) x) hw)))
  change Warp.error u (B.embed w) ≤ _
  rw [h]
  have hi : (∫ _ : ℝ, ε ∂timeMeasure) = ε := by simp [timeMeasure,Measure.real]
  refine le_trans ?_ hi.le
  apply integral_mono_ae (Warp.gap_integrable (Lp.memLp _) (Lp.memLp _)) (integrable_const _)
  filter_upwards [hh,Warp.flip_abs v] with t ht hv
  rw [Warp.gap,hv]
  apply positive_part he (abs_nonneg _)
  rwa [sq_abs]

end RegularCapacity.Panel
end

/-!
# A single normalized shock controls the full mean energy in its cell
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Panel

open MeasureTheory Filter Topology Set
open ScalarClock
open Warp (Clock)
open Noise (Space)
open Sampling (Uniform tick)
variable {k i j : ℕ} {δ ε s t : ℝ}
variable (hd : Uniform δ k) {u v : ℝ → ℝ}
open scoped InnerProductSpace
open Noise (head)

theorem energy_le (v w : Space) (hw : ‖w‖^2 = 1)
    (hs : ∀ᵐ t ∂timeMeasure, t ∉ cell δ i → w t = 0) :
    ⟪v,w⟫_ℝ ^ 2 ≤ energy δ v i := by
  have hm := (Lp.memLp v).indicator (measurable δ i).nullMeasurableSet
  let V := hm.toLp _
  have he : ⟪v,w⟫_ℝ = ⟪V,w⟫_ℝ := by
    rw [Response.pairing (D := v) (W := w) .rfl .rfl,Response.pairing hm.coeFn_toLp (W := w) .rfl]
    refine integral_congr_ae ?_
    filter_upwards [hs] with t ht
    by_cases h : t ∈ cell δ i
    · rw [indicator_of_mem h]
    rw [ht h,mul_zero,mul_zero]
  have hn : ‖V‖^2 = energy δ v i := by
    rw [Projection.norm_sq,energy,← integral_indicator (measurable _ _)]
    apply integral_congr_ae
    filter_upwards [hm.coeFn_toLp] with t ht
    rw [show V t = _ from ht]
    by_cases h : t ∈ cell δ i <;> simp [h]
  rw [he,← hn,← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm V w) 2).trans_eq
    (by rw [mul_pow,hw,mul_one])

def shock (δ : ℝ) (i : ℕ) : Space :=
  (√(δ/2))⁻¹ • (head (edge (δ/2) (2*i+1)) - head (edge (δ/2) (2*i)))

theorem even (hd : 0 ≤ δ) (i : ℕ) : edge (δ/2) (2*i) = edge δ i := by
  rw [edge,edge,Sampling.tick_eq (div_nonneg hd (by norm_num : (0:ℝ) ≤ 2)),Sampling.tick_eq hd,
    Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem mid (hd : 0 ≤ δ) (i : ℕ) :
    edge (δ/2) (2*i+1) ∈ Icc (edge δ i) (edge δ (i+1)) := by
  have hp := div_nonneg hd (by norm_num : (0:ℝ) ≤ 2)
  rw [← even hd i,← even hd (i+1)]
  exact ⟨ordered hp (by omega),ordered hp (by omega)⟩

theorem shock_support (hd : 0 ≤ δ) (i : ℕ) :
    ∀ᵐ t ∂timeMeasure, t ∉ cell δ i → shock δ i t = 0 := by
  have hh := mid hd i
  unfold shock
  rw [even hd i]
  generalize hx : edge (δ/2) (2*i+1) = x at *
  filter_upwards [Lp.coeFn_smul (√(δ/2))⁻¹ (head x - head (edge δ i)),
    Lp.coeFn_sub (head x) (head (edge δ i)),Noise.head_ae x,Noise.head_ae (edge δ i)]
    with t ht hu hv hw
  intro h
  rw [ht,Pi.smul_apply,hu,Pi.sub_apply,hv,hw]
  by_cases hl : t ≤ edge δ i
  · simp [hl,hl.trans hh.1]
  have hr : edge δ (i+1) < t := lt_of_not_ge fun he => h ⟨lt_of_not_ge hl,he⟩
  simp [hl,(hh.2.trans_lt hr).not_ge]

include hd

theorem shock_norm (hi : i < k) : ‖shock δ i‖ ^ 2 = 1 := by
  have hh := mid hd.1.le i
  have hv : edge (δ/2) (2*i+1) ∈ Icc (0:ℝ) 1 :=
    ⟨(hd.range hi.le).1.trans hh.1,hh.2.trans (hd.range hi).2⟩
  rw [shock,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,inv_pow,Real.sq_sqrt (by
    exact (half_pos hd.1).le),even hd.1.le,Warp.head_dist hv (show edge δ i ∈ Icc (0:ℝ) 1 from hd.range hi.le),
    abs_of_nonneg (sub_nonneg.mpr hh.1)]
  have hz := Sampling.tick_step (half_pos hd.1).le (2*i)
  change edge (δ/2) _ - edge (δ/2) _ = _ at hz
  rw [even hd.1.le] at hz
  rw [hz,inv_mul_cancel₀ (half_pos hd.1).ne']

end RegularCapacity.Panel
end

/-!
# Grid-preserving realization of an arbitrary target dominated in cell energy
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Panel

open MeasureTheory Filter Topology Set
open ScalarClock
open Warp (Clock)
open Noise (Space)
open Sampling (Uniform tick)
variable {k i j : ℕ} {δ ε s t : ℝ}
variable (hd : Uniform δ k) {u v : ℝ → ℝ}
variable (he : 0 < ε)

open Pulse (Trial Batch)
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
include hd he

def fitTrial (u : Space) (T : Trial μ) : Trial μ :=
  (((T.orient T.speed).normalize (clock hd he T.speed) (positive hd he T.speed)).stretch
    (clock hd he u) (positive hd he u))

theorem fit_state (u : Space) (T : Trial μ) (hi : i ≤ k) :
    (fitTrial hd he u T).state (edge δ i) = T.state (edge δ i) := by
  have ht : edge δ i ∈ Icc (0:ℝ) 1 := hd.range hi
  rw [fitTrial,Trial.state_stretch _ _ _ ht,fixed hd he u hi]
  have hh := (T.orient T.speed).state_normalize (clock hd he T.speed)
    (positive hd he T.speed) ht
  rwa [fixed hd he T.speed hi,Trial.orient_state _ _ ht] at hh

theorem fit_error (u : Space) (T : Trial μ)
    (hc : ∀ i : Fin k, energy δ u i ≤ energy δ T.speed i) :
    Warp.error u (fitTrial hd he u T).speed ≤ ε := by
  rw [fitTrial,Trial.speed_stretch]
  apply fit hd he u T.speed _ _ hc
  rw [Trial.speed_normalize,Trial.orient_speed]

omit he in
theorem regular (C : Clock) (hf : ∀ i ≤ k, C.time (edge δ i) = edge δ i)
    (ht : t ∈ Icc (0:ℝ) 1) : |C.time t - t| ≤ δ := by
  rcases ht.1.eq_or_lt with h|h
  · rw [← h,C.start,sub_self,abs_zero]
    exact hd.1.le
  obtain ⟨l,hl⟩ := piece hd ⟨h,ht.2⟩
  have ha := C.monotone hl.1.le
  have hb := C.monotone hl.2
  rw [hf l l.isLt.le] at ha
  rw [hf _ l.isLt] at hb
  exact abs_le.mpr ⟨by linarith only [ha,hl.2,length hd l],
    by linarith only [hb,hl.1,length hd l]⟩

theorem almost (u : Space) (T : Trial μ)
    (hv : ∀ i ≤ k, T.clock.time (edge δ i) = edge δ i)
    (ht : t ∈ Icc (0:ℝ) 1) :
    |(fitTrial hd he u T).clock.time t - t| ≤ δ := by
  refine regular hd _ ?_ ht
  intro i hi
  have hs : edge δ i ∈ Icc (0:ℝ) 1 := hd.range hi
  rw [← Trial.energy _ hs,fit_state hd he u T hi,Trial.energy _ hs,hv i hi]

end RegularCapacity.Panel
end
