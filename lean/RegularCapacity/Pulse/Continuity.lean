import RegularCapacity.Pulse.Batch
import RegularCapacity.Warp.Sign

/-!
# Uniform control of bounded Lipschitz tests by the cumulative variance
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Pulse

open MeasureTheory Filter Topology Set
open ProbabilityTheory ScalarClock
open Stochastic (Integrand ito)
open scoped InnerProductSpace
open MathFin.FilteredIto.CommonPredictable
open Noise (Space head)
open Warp (Clock)
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : NNReal → Ω → ℝ} (H : IsPreBrownianReal W μ) {s t : ℝ}
open Slide (avg)
variable {a ε : ℝ} {n m : ℕ}

structure Test (φ : ℝ → ℝ) : Prop where
  cont : Continuous φ
  bound : ∀ x, |φ x| ≤ 1
  lip : ∀ x y, |φ x - φ y| ≤ |x-y|

def observe (φ : ℝ → ℝ) (X : Lp ℝ 2 μ) := ∫ ω, φ (X ω) ∂μ

namespace Test

variable {φ : ℝ → ℝ} (h : Test φ)
include h

theorem integrable (X : Lp ℝ 2 μ) :
    Integrable (fun ω => φ (X ω)) μ :=
  (integrable_const (1:ℝ)).mono' (h.cont.comp_stronglyMeasurable
    (Lp.stronglyMeasurable X)).aestronglyMeasurable
      (Eventually.of_forall fun _ => by rw [Real.norm_eq_abs];exact h.bound _)

theorem norm (X : Lp ℝ 2 μ) : |observe φ X| ≤ 1 := by
  have hh : ∀ᵐ ω ∂μ, ‖φ (X ω)‖ ≤ 1 :=
    Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact h.bound _
  simpa [observe] using norm_integral_le_of_norm_le_const hh

theorem estimate (X Y : Lp ℝ 2 μ) : |observe φ X - observe φ Y| ≤ ‖X-Y‖ := by
  rw [observe,observe,← integral_sub (h.integrable X) (h.integrable Y)]
  have he := Endpoint.mean_abs_le (Lp.memLp (X-Y))
  rw [← Projection.norm_sq,Real.sqrt_sq (norm_nonneg _)] at he
  refine (abs_integral_le_integral_abs).trans (le_trans ?_ he)
  apply integral_mono_ae ((h.integrable X).sub (h.integrable Y)).abs
    ((Lp.memLp (X-Y)).integrable (by norm_num)).abs
  filter_upwards [Lp.coeFn_sub X Y] with ω hω
  simp only [hω,Pi.sub_apply]
  exact h.lip _ _

end Test

namespace Batch

variable (B : Batch μ) {φ : ℝ → ℝ}

def eval (φ : ℝ → ℝ) (t : ℝ) := avg (fun i => observe φ ((B.trial i).state t))

theorem eval_bound (h : Test φ) (t : ℝ) : |B.eval φ t| ≤ 1 := by
  simpa only [sub_zero,eval] using Slide.avg_bound (r := 0) B.nonempty
    (f := fun i => observe φ ((B.trial i).state t))
    (fun i => by rw [sub_zero];exact h.norm _)

theorem eval_sq (h : Test φ) (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    (B.eval φ s - B.eval φ t)^2 ≤ |B.clock.time s - B.clock.time t| := by
  unfold eval
  rw [← Slide.avg_sub]
  refine (Slide.sq_avg B.nonempty _).trans ?_
  have he (i : Fin B.n) := (pow_le_pow_left₀ (abs_nonneg _)
    (h.estimate ((B.trial i).state s) ((B.trial i).state t)) 2).trans_eq
    ((B.trial i).distance hs ht)
  simp only [sq_abs] at he
  refine (Slide.avg_mono he).trans_eq ?_
  rw [time,time]
  rcases le_total s t with hst|hst
  · rw [abs_of_nonpos (sub_nonpos.mpr (Slide.avg_mono fun i => (B.trial i).clock.monotone hst))]
    simp_rw [abs_of_nonpos (sub_nonpos.mpr (Warp.Clock.monotone _ hst))]
    simp only [neg_sub,Slide.avg_sub]
  rw [abs_of_nonneg (sub_nonneg.mpr (Slide.avg_mono fun i => (B.trial i).clock.monotone hst))]
  simp_rw [abs_of_nonneg (sub_nonneg.mpr (Warp.Clock.monotone _ hst))]
  rw [Slide.avg_sub]

theorem eval_normalize (C : Clock) (hp : ∀ᵐ t ∂timeMeasure, 0 < C.d t)
    (ht : t ∈ Icc (0:ℝ) 1) :
    (B.normalize C hp).eval φ (C.time t) = B.eval φ t := by
  simp only [eval,normalize,Trial.state_normalize _ _ _ ht]

theorem eval_translated (ha : a ∈ Icc (0:ℝ) (1/3)) (hn : 0 < n)
    (ht : t ∈ Icc (0:ℝ) 1) :
    (B.translated ha hn).eval φ t =
      avg (fun i : Fin n => B.eval φ ((Slide.clock (Slide.valid ha i)).time t)) := by
  let F (i : Fin n) (j : Fin B.n) :=
    observe φ (((B.trial j).stretch (Slide.clock (Slide.valid ha i))
      (Eventually.of_forall fun _ => Slide.positive _ _)).state t)
  rw [eval]
  refine (Slide.avg_pair F).trans ?_
  simp only [F,Trial.state_stretch _ _ _ ht,eval]

end Batch

end RegularCapacity.Pulse
end

/-!
# From a nearly uniform cumulative variance to unit variance rate
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Pulse

open MeasureTheory Filter Topology Set
open ProbabilityTheory ScalarClock
open Stochastic (Integrand ito)
open scoped InnerProductSpace
open MathFin.FilteredIto.CommonPredictable
open Noise (Space head)
open Warp (Clock)
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : NNReal → Ω → ℝ} (H : IsPreBrownianReal W μ) {s t : ℝ}
open Slide (avg)
variable {a ε : ℝ} {n m : ℕ}

namespace Batch
variable (B : Batch μ)

theorem eval_close (ha : a ∈ Icc (0:ℝ) (1/3)) (hn : 0 < n)
    (hC : Slide.Regular B.clock a) {C : Clock}
    (hp : ∀ᵐ t ∂timeMeasure, 0 < C.d t) (hd : C.deviation ≤ 16*a)
    {φ : ℝ → ℝ} (hφ : Test φ) (ht : t ∈ Icc (0:ℝ) 1) :
    |((B.translated ha hn).normalize C hp).eval φ t - B.eval φ t| ≤ √(20*a) := by
  obtain ⟨s,hs,he⟩ := C.onto ht
  have hh := (C.time_bound hs).trans hd
  rw [he] at hh
  rw [← he,eval_normalize _ _ _ hs,eval_translated _ ha hn hs,he]
  refine Slide.avg_bound hn (fun i => ?_)
  let D := Slide.clock (Slide.valid ha i)
  have hi := (D.time_bound hs).trans (Slide.deviation (Slide.valid ha i))
  have hx := hC (D.time s) (D.range s)
  have hy := hC t ht
  have hq : a^2 ≤ a := by nlinarith only [ha.1,(Slide.front ha).2]
  have hz : |B.clock.time (D.time s) - B.clock.time t| ≤ 20*a := by
    have hi' := (Slide.point_mem ha.1 i).2
    rcases abs_le.mp hi with ⟨h₁,h₂⟩
    rcases abs_le.mp hh with ⟨h₃,h₄⟩
    rcases abs_le.mp hx with ⟨h₅,h₆⟩
    rcases abs_le.mp hy with ⟨h₇,h₈⟩
    exact abs_le.mpr ⟨by linarith only [h₁,h₄,h₅,h₈,hi',hq],
      by linarith only [h₂,h₃,h₆,h₇,hi',hq]⟩
  exact Real.le_sqrt_of_sq_le ((sq_abs _).trans_le ((B.eval_sq hφ (D.range s) ht).trans hz))

theorem uniform (u : Space) (ha : a ∈ Ioc (0:ℝ) (1/3))
    (hC : Slide.Regular B.clock a) (hp : ∀ᵐ t ∂timeMeasure, 0 < B.clock.d t)
    (hb : ∀ D : Clock, D.deviation ≤ 16*a → ‖D.embed u - u‖^2 ≤ ε/6) :
    ∃ S : Batch μ, (∀ᵐ t ∂timeMeasure, S.clock.d t = 1) ∧
      Warp.error u S.speed ≤ ε + 4 * Warp.error u B.speed ∧
      ∀ φ, Test φ → ∀ t ∈ Icc (0:ℝ) 1, |S.eval φ t - B.eval φ t| ≤ √(20*a) := by
  obtain ⟨n,hn,hd⟩ := Slide.smooth ha hC
  have ha' : a ∈ Icc (0:ℝ) (1/3) := Ioc_subset_Icc_self ha
  let C := Slide.mixture hn (Slide.shifted ha' B.clock)
  have hc : ∀ᵐ t ∂timeMeasure, 0 < C.d t :=
    Slide.positive_mixture hn fun i => Slide.positive_move (Slide.clock (Slide.valid ha' i))
      (Eventually.of_forall fun _ => Slide.positive _ _) hp
  let F := B.translated ha' hn
  let S := F.normalize C hc
  refine ⟨S,F.normalized C hc (fun _ ht => B.translated_time _ _ ht),?_,
    fun _ hφ _ ht => B.eval_close _ _ hC hc hd hφ ht⟩
  have he : C.rescale S.speed =ᵐ[timeMeasure]
      Slide.mean (fun i : Fin n => ⇑(Slide.transport ha' B.speed i)) := by
    have hh := (C.embed_ae S.speed).symm
    rw [show C.embed S.speed = F.speed from F.speed_normalize C hc] at hh
    exact hh.trans (B.translated_speed ha' hn)
  refine (Slide.normalize ha' hn u B.speed (ε/6) hb hd (Lp.memLp _) he).trans_eq ?_
  ring

end Batch

end RegularCapacity.Pulse
end

/-!
# Orient the mean speed without changing any of the predicted states
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Pulse

open MeasureTheory Filter Topology Set
open ProbabilityTheory ScalarClock
open Stochastic (Integrand ito)
open scoped InnerProductSpace
open MathFin.FilteredIto.CommonPredictable
open Noise (Space head)
open Warp (Clock)
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : NNReal → Ω → ℝ} (H : IsPreBrownianReal W μ) {s t : ℝ}
open Slide (avg)
variable {a ε : ℝ} {n m : ℕ}

namespace Trial
variable (T : Trial μ) (u : Space)

theorem phase_past (ht : t ∈ Icc (0:ℝ) 1) :
    (Bridge.filtration (Noise.valid T.valid (Warp.flip u))).space t =
      (Bridge.filtration T.valid).space t := by
  have hh (r : ℝ) (hr : r ∈ Icc 0 t) : Noise.Early t (Warp.flip u (head r)) := by
    apply Warp.flip_initial
    filter_upwards [Noise.head_early r] with x hx
    exact fun h => hx (hr.2.trans_lt h)
  exact le_antisymm (Noise.past_le T.valid _ ht.2 ht hh)
    (Noise.past_ge T.valid _ ht.2 ht fun r hr =>
      ⟨_,hh r hr,Warp.flip_twice _ _⟩)

def orient := T.recode (Warp.flip u) (T.phase_past u (right_mem_Icc.mpr zero_le_one))

theorem orient_state (ht : t ∈ Icc (0:ℝ) 1) :
    (T.orient u).state t = T.state t := T.recode_state _ _ (T.phase_past u ht)

theorem orient_speed : (T.orient u).speed = Warp.flip u T.speed := by
  have he := T.recode_speed (Warp.flip u) (T.phase_past u (right_mem_Icc.mpr zero_le_one))
    (Warp.flip_onto u)
  exact (Warp.flip_twice u _).symm.trans (congrArg (Warp.flip u) he)

end Trial

namespace Batch
variable (B : Batch μ)

def orient : Batch μ := ⟨B.n,B.nonempty,fun i => (B.trial i).orient B.speed⟩

theorem orient_speed : B.orient.speed = Warp.flip B.speed B.speed := by
  apply Lp.ext
  filter_upwards [B.orient.speed_ae,Warp.flip_ae B.speed B.speed,B.speed_ae,
    ae_all_iff.mpr fun i => Warp.flip_ae B.speed (B.trial i).speed] with t ht hu hh hf
  rw [ht,hu,hh]
  simp only [mean,orient,Trial.orient_speed,hf,Slide.avg_mul]

theorem orient_nonneg : ∀ᵐ t ∂timeMeasure, 0 ≤ B.orient.speed t := by
  rw [orient_speed]
  filter_upwards [Warp.flip_abs B.speed] with t ht
  rw [ht]
  exact abs_nonneg _

theorem orient_eval (φ : ℝ → ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    B.orient.eval φ t = B.eval φ t := by
  simp only [eval,orient,Trial.orient_state _ _ ht]

theorem orient_density : B.orient.clock.d =ᵐ[timeMeasure] B.clock.d := by
  apply Slide.clock_unique
  intro t ht
  rw [← B.orient.state_mass ht,← B.state_mass ht]
  simp only [orient,Trial.orient_state _ _ ht]

structure Standard : Prop where
  unit : ∀ᵐ t ∂timeMeasure, B.clock.d t = 1
  nonneg : ∀ᵐ t ∂timeMeasure, 0 ≤ B.speed t

theorem standard (hd : ∀ᵐ t ∂timeMeasure, B.clock.d t = 1) : B.orient.Standard :=
  ⟨B.orient_density.trans hd,B.orient_nonneg⟩

theorem standardize (u : Space) (ha : a ∈ Ioc (0:ℝ) (1/3))
    (hC : Slide.Regular B.clock a) (hp : ∀ᵐ t ∂timeMeasure, 0 < B.clock.d t)
    (hb : ∀ D : Clock, D.deviation ≤ 16*a → ‖D.embed u - u‖^2 ≤ ε/6) :
    ∃ S : Batch μ, S.Standard ∧ Warp.error u S.speed ≤ ε + 4 * Warp.error u B.speed ∧
      ∀ φ, Test φ → ∀ t ∈ Icc (0:ℝ) 1, |S.eval φ t - B.eval φ t| ≤ √(20*a) := by
  obtain ⟨F,hf,he,hl⟩ := B.uniform u ha hC hp hb
  refine ⟨F.orient,F.standard hf,?_,fun φ hφ t ht => ?_⟩
  · rw [orient_speed]
    exact (Warp.flip_error _ _).trans he
  rw [orient_eval _ _ ht]
  exact hl φ hφ t ht

end Batch

end RegularCapacity.Pulse
end
