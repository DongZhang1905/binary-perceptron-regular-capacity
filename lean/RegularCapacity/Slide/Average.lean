import RegularCapacity.Slide.Mass
import RegularCapacity.Warp.Deviation

/-!
# The squared positive part of the shortfall decreases under averaging
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Slide

open MeasureTheory Filter Topology Set
open ScalarClock
open Warp (Clock)
open Noise (Space)
variable {a r s t : ℝ} {u v : ℝ → ℝ} {n i : ℕ}
variable {C : Clock} {g : ℝ → ℝ}

open Warp (error gap)

theorem sq_avg (hn : 0 < n) (f : Fin n → ℝ) : avg f ^ 2 ≤ avg (fun i => (f i)^2) := by
  have h : avg (fun i => 2 * avg f * f i - (avg f)^2) ≤
      avg (fun i => (f i)^2) := by
    apply avg_mono
    intro i
    nlinarith only [sq_nonneg (f i - avg f)]
  rw [avg_sub,avg_const hn,avg_mul] at h
  linarith only [h]

theorem gap_avg (hn : 0 < n) (x : ℝ) (f : Fin n → ℝ) :
    (max (x - avg f) 0)^2 ≤ avg (fun i => (max (x - f i) 0)^2) := by
  apply le_trans _ (sq_avg hn (fun i => max (x - f i) 0))
  apply pow_le_pow_left₀ (le_max_right _ _)
  refine max_le ?_ (avg_nonneg (fun i => le_max_right _ _))
  have hh := avg_mono (f := fun i => x - f i) (fun i => le_max_left _ 0)
  rwa [avg_sub,avg_const hn] at hh

def mean (F : Fin n → ℝ → ℝ) (t : ℝ) := avg (fun i => F i t)

theorem mean_mem (_hn : 0 < n) {F : Fin n → ℝ → ℝ}
    (hf : ∀ i, MemLp (F i) 2 timeMeasure) :
    MemLp (mean F) 2 timeMeasure := by
  have hm := (memLp_finsetSum Finset.univ (fun i _ => hf i)).const_mul (n:ℝ)⁻¹
  refine hm.ae_eq (Eventually.of_forall fun t => ?_)
  simp only [mean,avg,div_eq_mul_inv,mul_comm]

theorem mean_error (hn : 0 < n) (h : Space) {F : Fin n → ℝ → ℝ}
    (hf : ∀ i, MemLp (F i) 2 timeMeasure) :
    error h (mean F) ≤ avg (fun i => error h (F i)) := by
  have hi (i : Fin n) := Warp.gap_integrable (Lp.memLp h) (hf i)
  unfold error
  rw [← avg_integral (f := fun i => gap h (F i)) hi]
  exact integral_mono (Warp.gap_integrable (Lp.memLp h) (mean_mem hn hf))
    (avg_int (f := fun i => gap h (F i)) hi)
    fun t => gap_avg hn (h t) (fun i => F i t)

theorem error_ae {v w : ℝ → ℝ} (u : ℝ → ℝ) (h : v =ᵐ[timeMeasure] w) :
    error u v = error u w := by
  apply integral_congr_ae
  filter_upwards [h] with t ht
  rw [gap,gap,ht]

theorem same_error (C : Clock) (u v : Space) :
    error (C.embed u) (C.embed v) = error u v := by
  rw [error,error,← (C.substitute (Warp.gap_integrable (Lp.memLp u) (Lp.memLp v))).2]
  refine integral_congr_ae ?_
  filter_upwards [C.embed_ae u,C.embed_ae v] with t hu hv
  rw [gap,gap,hu,hv,Warp.Clock.rescale,Warp.Clock.rescale,← mul_sub]
  rcases le_total (u (C.time t) - v (C.time t)) 0 with h|h
  · rw [max_eq_right h,max_eq_right (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) h)]
    simp
  rw [max_eq_left h,max_eq_left (mul_nonneg (Real.sqrt_nonneg _) h),
    mul_pow,Real.sq_sqrt (C.nonneg _)]

theorem moved_error (C : Clock) (u v : Space) :
    error u (C.embed v) ≤ 2 * ‖C.embed u - u‖^2 + 2 * error u v := by
  have he := Warp.triangle u (C.embed u) (Lp.memLp (C.embed v))
  rwa [norm_sub_rev,same_error] at he

end RegularCapacity.Slide
end

/-!
# Small uniform errors of the clock suffice for approximation in mean square
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Slide

open MeasureTheory Filter Topology Set
open ScalarClock
open Warp (Clock)
open Noise (Space)
variable {a r s t : ℝ} {u v : ℝ → ℝ} {n i : ℕ}
variable {C : Clock} {g : ℝ → ℝ}

open Warp (error gap)

def transport (ha : a ∈ Icc (0:ℝ) (1/3)) (u : Space) (i : Fin n) : Space :=
  (clock (valid ha i)).embed u

theorem average_bound (ha : a ∈ Icc (0:ℝ) (1/3)) (hn : 0 < n) (u v : Space)
    (e : ℝ) (hb : ∀ B : Clock, B.deviation ≤ 16*a → ‖B.embed u - u‖^2 ≤ e) :
    error u (mean (fun i : Fin n => ⇑(transport ha v i))) ≤ 2 * e + 2 * error u v := by
  have hi (i : Fin n) := Lp.memLp (transport ha v i)
  refine (mean_error hn u (F := fun i : Fin n => ⇑(transport ha v i)) hi).trans ?_
  refine le_trans ?_ (avg_const hn (2 * e + 2 * error u v)).le
  apply avg_mono
  intro i
  refine (moved_error (clock (valid ha i)) u v).trans ?_
  have hh := hb (clock (valid ha i)) ((deviation (valid ha i)).trans (by
    linarith only [(point_mem ha.1 i).2,ha.1]))
  linarith only [hh]

theorem control (u : Space) {ε : ℝ} (hε : 0 < ε) :
    ∃ a ∈ Ioc (0:ℝ) (1/3), 16*a ≤ ε ∧
      ∀ B : Clock, B.deviation ≤ 16*a → ‖B.embed u - u‖^2 ≤ ε/6 := by
  obtain ⟨δ,hδ,h⟩ := Warp.stable u (√(ε/6)) (by positivity)
  let a := min (1/3:ℝ) (min (ε/16) (δ/32))
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a,⟨ha,min_le_left _ _⟩,?_,?_⟩
  · linarith only [(min_le_right (1/3:ℝ) _).trans (min_le_left (ε/16) (δ/32))]
  intro B hB
  have hd : B.deviation < δ := by
    unfold a at hB
    linarith only [hB,hδ,(min_le_right (1/3:ℝ) _).trans (min_le_right (ε/16) (δ/32))]
  exact (Real.le_sqrt (norm_nonneg _) (by positivity)).mp (h B hd).le

theorem normalize (ha : a ∈ Icc (0:ℝ) (1/3)) (hn : 0 < n) (u v : Space)
    (e : ℝ) (hb : ∀ B : Clock, B.deviation ≤ 16*a → ‖B.embed u - u‖^2 ≤ e)
    (hC : C.deviation ≤ 16*a) (hw : MemLp g 2 timeMeasure)
    (he : C.rescale g =ᵐ[timeMeasure] mean (fun i : Fin n => ⇑(transport ha v i))) :
    error u g ≤ 6 * e + 4 * error u v := by
  have hh := Warp.normalized C u (mean_mem hn (F := fun i : Fin n => ⇑(transport ha v i))
    fun _ => Lp.memLp _) hw he
  linarith only [hh,hb C hC,average_bound ha hn u v e hb]

theorem nearby (ha : a ∈ Icc (0:ℝ) (1/3)) (hC : Regular C a)
    (ht : t ∈ Icc (0:ℝ) 1) (i : Fin n) :
    |(shifted ha C i).time t - t| ≤ 3*a := by
  let B := clock (valid ha i)
  have h := (B.time_bound ht).trans (deviation (valid ha i))
  have hc := hC _ (B.range t)
  have hq : a^2 ≤ a := by nlinarith only [ha.1,(front ha).2]
  rw [shifted,move_time]
  change |C.time (B.time t) - t| ≤ 3*a
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp h).1,(abs_le.mp hc).1,
    (point_mem ha.1 i).2,hq],by linarith only [(abs_le.mp h).2,(abs_le.mp hc).2,
    (point_mem ha.1 i).2,hq]⟩

end RegularCapacity.Slide
end

/-!
# Uniform seeds, refinement and identification of mixed clock densities
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Slide

open MeasureTheory Filter Topology Set
open ScalarClock
open Warp (Clock)
open Noise (Space)
variable {a r s t : ℝ} {u v : ℝ → ℝ} {n i : ℕ}
variable {C : Clock} {g : ℝ → ℝ}
variable {m : ℕ}

theorem avg_pair (f : Fin n → Fin m → ℝ) :
    avg (fun i : Fin (n*m) => Function.uncurry f (finProdFinEquiv.symm i)) =
      avg (fun i => avg (f i)) := by
  unfold avg
  rw [finProdFinEquiv.symm.sum_comp (Function.uncurry f),Fintype.sum_prod_type,
    ← Finset.sum_div,Nat.cast_mul,div_div,mul_comm (m:ℝ)]
  rfl

theorem avg_bound (hn : 0 < n) {f : Fin n → ℝ} (h : ∀ i, |f i - r| ≤ a) :
    |avg f - r| ≤ a := by
  have hl := avg_mono (f := fun _ => r-a) (g := f)
    (fun i => by linarith only [(abs_le.mp (h i)).1])
  have hu := avg_mono (f := f) (g := fun _ => r+a)
    (fun i => by linarith only [(abs_le.mp (h i)).2])
  rw [avg_const hn] at hl hu
  exact abs_le.mpr ⟨by linarith only [hl],by linarith only [hu]⟩

theorem mixture_time (hn : 0 < n) (F : Fin n → Clock) (t : ℝ) :
    (mixture hn F).time t = avg (fun i => (F i).time t) := by
  change (∫ r in Iic t, (∑ i, (F i).d r) / (n:ℝ) ∂timeMeasure) = _
  rw [integral_div,integral_finsetSum _ (f := fun i => (F i).d)
    (fun i _ => (F i).integrable.integrableOn)]
  rfl

theorem clock_unique (B C : Clock) (he : ∀ t ∈ Icc (0:ℝ) 1, B.time t = C.time t) :
    B.d =ᵐ[timeMeasure] C.d := by
  have hz := Noise.zero_of_initial (B.integrable.sub C.integrable) fun t ht => by
    erw [integral_sub B.integrable.integrableOn C.integrable.integrableOn]
    exact sub_eq_zero.mpr (he t ht)
  exact hz.mono fun _ h => sub_eq_zero.mp h

theorem unit_clock (C : Clock) (he : ∀ t ∈ Icc (0:ℝ) 1, C.time t = t) :
    C.d =ᵐ[timeMeasure] fun _ => (1:ℝ) := by
  have hz := Noise.zero_of_initial (C.integrable.sub (integrable_const (1:ℝ))) fun t ht => by
    erw [integral_sub C.integrable.integrableOn (integrable_const _)]
    exact sub_eq_zero.mpr ((he t ht).trans (Warp.Clock.mass ht).symm)
  exact hz.mono fun _ h => sub_eq_zero.mp h

theorem avg_embed (B : Clock) (F : Fin n → Space) (u : Space)
    (he : ⇑u =ᵐ[timeMeasure] mean (fun i => ⇑(F i))) :
    ⇑(B.embed u) =ᵐ[timeMeasure] mean (fun i => ⇑(B.embed (F i))) := by
  filter_upwards [B.embed_ae u,B.pull he,ae_all_iff.mpr (fun i => B.embed_ae (F i))]
    with t ht hu hf
  have hv : mean (fun i => ⇑(B.embed (F i))) t =
      √(B.d t) * mean (fun i => ⇑(F i)) (B.time t) := by
    unfold mean
    simp_rw [hf,Warp.Clock.rescale]
    rw [avg_mul]
  rw [ht,hv,Warp.Clock.rescale]
  rcases (B.nonneg t).eq_or_lt with h|h
  · simp [← h]
  rw [hu h]

end RegularCapacity.Slide
end
