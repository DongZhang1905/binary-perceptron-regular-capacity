import RegularCapacity.Warp.Head

/-!
# Clock discrepancies control transport of interval indicators
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Warp

open MeasureTheory Filter Topology Set
open Projection (TimeChange)
open ScalarClock
open scoped InnerProductSpace
variable {r s t : ℝ} {p u v : ℝ → ℝ}
open Noise (Space Early head)
variable (C : Clock)

namespace Clock

def deviation := ∫ t, |C.d t - 1| ∂timeMeasure

theorem dev_nonneg : 0 ≤ C.deviation := integral_nonneg (fun _ => abs_nonneg _)

theorem dev_int : Integrable (fun t => |C.d t - 1|) timeMeasure :=
  (C.integrable.sub (integrable_const 1)).abs

theorem mass (ht : t ∈ Icc (0:ℝ) 1) : (∫ _ in Iic t, (1:ℝ) ∂timeMeasure) = t := by
  rw [timeMeasure,Measure.restrict_restrict measurableSet_Iic,inter_comm,Ioc_inter_Iic,
    min_eq_right ht.2,setIntegral_const,Measure.real,Real.volume_Ioc,sub_zero,
    ENNReal.toReal_ofReal ht.1,smul_eq_mul,mul_one]

theorem time_bound (ht : t ∈ Icc (0:ℝ) 1) : |C.time t - t| ≤ C.deviation := by
  have hh : C.time t - t = ∫ s in Iic t, C.d s - 1 ∂timeMeasure := by
    rw [integral_sub C.integrable.integrableOn (integrable_const _),mass ht]
    rfl
  rw [hh]
  refine (abs_integral_le_integral_abs).trans ?_
  exact setIntegral_le_integral C.dev_int (Eventually.of_forall fun _ => abs_nonneg _)

theorem sqrt_bound (hr : 0 ≤ r) : (√r - 1)^2 ≤ |r - 1| := by
  rcases le_total r 1 with h|h
  · have hh : √r ≤ 1 := by simpa using Real.sqrt_le_sqrt h
    rw [abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith only [Real.sq_sqrt hr,mul_nonneg (Real.sqrt_nonneg r) (sub_nonneg.mpr hh)]
  have hh : 1 ≤ √r := by simpa using Real.sqrt_le_sqrt h
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  nlinarith only [Real.sq_sqrt hr,hh]

theorem head_transport (t : ℝ) :
    ‖C.embed (head (C.time t)) - head t‖ ^ 2 ≤ C.deviation := by
  let A := C.embed (head (C.time t))
  rw [Projection.norm_sq]
  apply integral_mono_ae (Lp.memLp (A-head t)).integrable_sq C.dev_int
  filter_upwards [C.embed_head t,Noise.head_ae t,Lp.coeFn_sub A (head t)] with r ha hb hc
  change (A-head t : Space) r ^ 2 ≤ _
  rw [hc,Pi.sub_apply,show A r = _ from ha,hb]
  by_cases h : r ≤ t
  · simpa only [Set.indicator_of_mem (show r ∈ Iic t from h)] using sqrt_bound (C.nonneg r)
  simp [h,abs_nonneg]

end Clock

end RegularCapacity.Warp
end

/-!
# Uniform control of a fixed vector by the deviation of a clock
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Warp

open MeasureTheory Filter Topology Set
open Projection (TimeChange)
open ScalarClock
open scoped InnerProductSpace
variable {r s t : ℝ} {p u v : ℝ → ℝ}
open Noise (Space Early head)
variable (C : Clock)

def Stable (u : Space) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ B : Clock, B.deviation < δ → ‖B.embed u - u‖ < ε

def stableSpace : Submodule ℝ Space where
  carrier := {u | Stable u}
  zero_mem' := by
    intro ε he
    exact ⟨1,zero_lt_one,fun B _ => by simp [he]⟩
  add_mem' := by
    intro u v hu hv ε he
    obtain ⟨a,ha,hu'⟩ := hu _ (half_pos he)
    obtain ⟨b,hb,hv'⟩ := hv _ (half_pos he)
    refine ⟨min a b,lt_min ha hb,?_⟩
    intro B hB
    rw [map_add,add_sub_add_comm]
    exact (norm_add_le _ _).trans_lt ((add_lt_add (hu' B (lt_min_iff.mp hB).1)
      (hv' B (lt_min_iff.mp hB).2)).trans_eq (add_halves _))
  smul_mem' := by
    intro x u hu ε he
    by_cases hx : x = 0
    · exact ⟨1,zero_lt_one,fun B _ => by simp [hx,he]⟩
    have hx' := norm_pos_iff.mpr hx
    obtain ⟨a,ha,hu'⟩ := hu _ (div_pos he hx')
    refine ⟨a,ha,fun B hB => ?_⟩
    rw [map_smul,← smul_sub,norm_smul]
    exact (lt_div_iff₀' hx').mp (hu' B hB)

theorem closed_stable : IsClosed (stableSpace : Set Space) := by
  apply isClosed_of_closure_subset
  intro u hu ε he
  obtain ⟨v,hv,hd⟩ := Metric.mem_closure_iff.mp hu (ε/3) (by positivity)
  obtain ⟨δ,hδ,hv'⟩ := hv (ε/3) (by positivity)
  refine ⟨δ,hδ,?_⟩
  intro B hB
  rw [dist_eq_norm] at hd
  have hx : B.embed u - u = B.embed (u-v) + (B.embed v - v) + (v-u) := by
    rw [map_sub]
    abel
  rw [hx]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_sub_rev v u]
  have ha := norm_add_le (B.embed (u-v)) (B.embed v - v)
  rw [B.embed.norm_map] at ha
  linarith only [ha,hd,hv' B hB]

end RegularCapacity.Warp
end

/-!
# Strong convergence by density of Brownian time intervals
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Warp

open MeasureTheory Filter Topology Set
open Projection (TimeChange)
open ScalarClock
open scoped InnerProductSpace
variable {r s t : ℝ} {p u v : ℝ → ℝ}
open Noise (Space Early head)
variable (C : Clock)

theorem head_dist (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖head s - head t‖^2 = |s - t| := by
  rw [norm_sub_sq_real,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
    Noise.head_cov hs hs,Noise.head_cov hs ht,Noise.head_cov ht ht,min_self,min_self]
  rcases le_total s t with h|h
  · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)];ring
  rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)];ring

theorem head_bound (ht : t ∈ Icc (0:ℝ) 1) :
    ‖C.embed (head t) - head t‖ ≤ 2 * √C.deviation := by
  have hu : ‖C.embed (head t) - C.embed (head (C.time t))‖ ≤ √C.deviation := by
    rw [← map_sub,C.embed.norm_map,norm_sub_rev]
    exact Real.le_sqrt_of_sq_le ((head_dist (C.range t) ht).trans_le (C.time_bound ht))
  have hv := Real.le_sqrt_of_sq_le (C.head_transport t)
  rw [two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (C.embed (head (C.time t))) _).trans
    (add_le_add hu hv)

theorem stable (u : Space) : Stable u := by
  have he : stableSpace = ⊤ := by
    apply Noise.dense _ closed_stable
    intro t ht ε hε
    refine ⟨(ε/2)^2,by positivity,?_⟩
    intro B hB
    have hh : √B.deviation < ε/2 :=
      (Real.sqrt_lt B.dev_nonneg (half_pos hε).le).mpr hB
    exact (head_bound B ht).trans_lt (by linarith only [hh])
  change u ∈ stableSpace
  rw [he]
  exact Submodule.mem_top

theorem tendsto_embed {ι : Type*} {f : Filter ι} {B : ι → Clock}
    (h : Tendsto (fun i => (B i).deviation) f (𝓝 0)) (u : Space) :
    Tendsto (fun i => (B i).embed u) f (𝓝 u) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨δ,hδ,he⟩ := stable u ε hε
  filter_upwards [h.eventually (gt_mem_nhds hδ)] with i hi
  rw [dist_eq_norm]
  exact he (B i) hi

end RegularCapacity.Warp
end

/-!
# A one-sided error estimate for normalization of the mean speed
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Warp

open MeasureTheory Filter Topology Set
open Projection (TimeChange)
open ScalarClock
open scoped InnerProductSpace
variable {r s t : ℝ} {p u v : ℝ → ℝ}
open Noise (Space Early head)
variable (C : Clock)

def gap (u v : ℝ → ℝ) (t : ℝ) := (max (u t - v t) 0)^2

def error (u v : ℝ → ℝ) := ∫ t, gap u v t ∂timeMeasure

theorem error_nonneg (u v : ℝ → ℝ) : 0 ≤ error u v :=
  integral_nonneg fun _ => sq_nonneg _

theorem gap_integrable (hu : MemLp u 2 timeMeasure) (hv : MemLp v 2 timeMeasure) :
    Integrable (gap u v) timeMeasure := by
  have hi := (hu.sub hv).integrable_sq
  refine hi.mono' (((hu.aemeasurable.sub hv.aemeasurable).max aemeasurable_const).pow_const
    2).aestronglyMeasurable (Eventually.of_forall ?_)
  intro t
  rw [gap,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),Pi.sub_apply]
  rcases le_total (u t - v t) 0 with h|h
  · rw [max_eq_right h]
    simpa using sq_nonneg (u t - v t)
  rw [max_eq_left h]

theorem gap_le (x y z : ℝ) :
    (max (x-z) 0)^2 ≤ 2 * (x-y)^2 + 2 * (max (y-z) 0)^2 := by
  rcases le_total (x-z) 0 with hx|hx
  · rw [max_eq_right hx]
    nlinarith only [sq_nonneg (x-y),sq_nonneg (max (y-z) 0)]
  rw [max_eq_left hx]
  have hh : x-z ≤ x-y+max (y-z) 0 := by linarith only [le_max_left (y-z) 0]
  refine (pow_le_pow_left₀ hx hh 2).trans ?_
  nlinarith only [sq_nonneg (x-y-max (y-z) 0)]

theorem triangle (u v : Space) (hw : MemLp p 2 timeMeasure) :
    error u p ≤ 2 * ‖u-v‖^2 + 2 * error v p := by
  have ha := (Lp.memLp (u-v)).integrable_sq
  have hb := gap_integrable (Lp.memLp v) hw
  rw [error,error,Projection.norm_sq,← integral_const_mul,← integral_const_mul,
    ← integral_add (ha.const_mul _) (hb.const_mul _)]
  apply integral_mono_ae (gap_integrable (Lp.memLp u) hw) ((ha.const_mul _).add (hb.const_mul _))
  filter_upwards [Lp.coeFn_sub u v] with t ht
  simp only [Pi.add_apply,ht,Pi.sub_apply]
  exact gap_le _ _ _

theorem normalized {w : ℝ → ℝ} (u : Space) (hv : MemLp v 2 timeMeasure)
    (hw : MemLp w 2 timeMeasure) (he : ∀ᵐ t ∂timeMeasure, C.rescale w t = v t) :
    error u w ≤ 2 * ‖C.embed u - u‖^2 + 2 * error u v := by
  refine le_trans (le_of_eq ?_) (triangle (C.embed u) u hv)
  rw [error,error,← (C.substitute (gap_integrable (Lp.memLp u) hw)).2]
  refine integral_congr_ae ?_
  filter_upwards [he,C.embed_ae u] with t ht hu
  rw [gap,gap,hu,← ht,Clock.rescale,Clock.rescale,← mul_sub]
  rcases le_total (u (C.time t) - w (C.time t)) 0 with h|h
  · rw [max_eq_right h,max_eq_right (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) h)]
    simp
  rw [max_eq_left h,max_eq_left (mul_nonneg (Real.sqrt_nonneg _) h),
    mul_pow,Real.sq_sqrt (C.nonneg _)]

end RegularCapacity.Warp
end
