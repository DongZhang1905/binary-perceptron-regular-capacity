import RegularCapacity.Pulse.Transport
import RegularCapacity.Slide.Average

/-!
# Martingales with an independent, uniformly distributed finite initial seed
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

structure Batch (μ : Measure Ω) where
  n : ℕ
  nonempty : 0 < n
  trial : Fin n → Trial μ

namespace Batch

variable (B : Batch μ)

def clock := Slide.mixture B.nonempty (fun i => (B.trial i).clock)

def mean (t : ℝ) := avg (fun i => (B.trial i).speed t)

theorem mem : MemLp B.mean 2 timeMeasure :=
  Slide.mean_mem B.nonempty (F := fun i => ⇑(B.trial i).speed) fun _ => Lp.memLp _

def speed : Space := B.mem.toLp _

theorem speed_ae : ⇑B.speed =ᵐ[timeMeasure] B.mean := MemLp.coeFn_toLp _

theorem square : ∀ᵐ t ∂timeMeasure, B.speed t ^ 2 ≤ B.clock.d t := by
  filter_upwards [B.speed_ae,ae_all_iff.mpr fun i => (B.trial i).square] with t ht hx
  rw [ht]
  exact (Slide.sq_avg B.nonempty _).trans (Slide.avg_mono hx)

theorem time (t : ℝ) : B.clock.time t = avg (fun i => (B.trial i).clock.time t) :=
  Slide.mixture_time B.nonempty _ t

theorem state_mass (ht : t ∈ Icc (0:ℝ) 1) :
    avg (fun i => ‖(B.trial i).state t‖^2) = B.clock.time t := by
  simp only [Trial.energy _ ht,time]

theorem unit_iff :
    (∀ᵐ t ∂timeMeasure, B.clock.d t = 1) ↔ (∀ t ∈ Icc (0:ℝ) 1, B.clock.time t = t) := by
  refine ⟨fun h t ht => ?_,Slide.unit_clock B.clock⟩
  exact (integral_congr_ae (ae_restrict_of_ae h)).trans (Warp.Clock.mass ht)

def normalize (C : Clock) (hp : ∀ᵐ t ∂timeMeasure, 0 < C.d t) : Batch μ :=
  ⟨B.n,B.nonempty,fun i => (B.trial i).normalize C hp⟩

theorem time_normalize (C : Clock) (hp : ∀ᵐ t ∂timeMeasure, 0 < C.d t)
    (ht : t ∈ Icc (0:ℝ) 1) :
    (B.normalize C hp).clock.time (C.time t) = B.clock.time t := by
  rw [time,time]
  simp only [normalize,Trial.clock_normalize _ _ _ ht]

theorem speed_normalize (C : Clock) (hp : ∀ᵐ t ∂timeMeasure, 0 < C.d t) :
    C.embed (B.normalize C hp).speed = B.speed := by
  apply Lp.ext
  have he := Slide.avg_embed C (fun i => ((B.trial i).normalize C hp).speed)
    (B.normalize C hp).speed (B.normalize C hp).speed_ae
  simp only [Trial.speed_normalize] at he
  exact he.trans B.speed_ae.symm

theorem normalized (C : Clock) (hp : ∀ᵐ t ∂timeMeasure, 0 < C.d t)
    (he : ∀ t ∈ Icc (0:ℝ) 1, B.clock.time t = C.time t) :
    ∀ᵐ t ∂timeMeasure, (B.normalize C hp).clock.d t = 1 := by
  rw [unit_iff]
  intro t ht
  obtain ⟨s,hs,rfl⟩ := C.onto ht
  exact (time_normalize B C hp hs).trans (he _ hs)

theorem density : B.clock.d =ᵐ[timeMeasure]
    fun t => avg (fun i => ∫ ω, ((B.trial i).w (t.toNNReal,ω))^2 ∂μ) :=
  EventuallyEq.rfl

theorem first : ⇑B.speed =ᵐ[timeMeasure]
    fun t => avg (fun i => ∫ ω, (B.trial i).w (t.toNNReal,ω) ∂μ) := by
  filter_upwards [B.speed_ae,ae_all_iff.mpr fun i => first_ae (B.trial i).valid (B.trial i).w]
    with t ht hu
  rw [ht,mean]
  change avg (fun i => Pulse.first (B.trial i).valid (B.trial i).w t) = _
  simp_rw [hu]
  rfl

end Batch

end RegularCapacity.Pulse
end

/-!
# Apply all translations using a second finite seed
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

def translated {a : ℝ} (ha : a ∈ Icc (0:ℝ) (1/3)) (hn : 0 < n) : Batch μ where
  n := n * B.n
  nonempty := mul_pos hn B.nonempty
  trial i := (B.trial (finProdFinEquiv.symm i).2).stretch
    (Slide.clock (Slide.valid ha (finProdFinEquiv.symm i).1))
    (Eventually.of_forall fun _ => Slide.positive _ _)

theorem translated_time (ha : a ∈ Icc (0:ℝ) (1/3)) (hn : 0 < n)
    (ht : t ∈ Icc (0:ℝ) 1) :
    (B.translated ha hn).clock.time t =
      (Slide.mixture hn (Slide.shifted ha B.clock)).time t := by
  let F (i : Fin n) (j : Fin B.n) :=
    ((B.trial j).stretch (Slide.clock (Slide.valid ha i))
      (Eventually.of_forall fun _ => Slide.positive _ _)).clock.time t
  rw [time,Slide.mixture_time]
  refine (Slide.avg_pair F).trans ?_
  simp only [F,Trial.clock_stretch _ _ _ ht,Slide.shifted,Slide.move_time,B.time]

theorem translated_speed (ha : a ∈ Icc (0:ℝ) (1/3)) (hn : 0 < n) :
    ⇑(B.translated ha hn).speed =ᵐ[timeMeasure]
      Slide.mean (fun i : Fin n => ⇑(Slide.transport ha B.speed i)) := by
  have h (i : Fin n) := Slide.avg_embed (Slide.clock (Slide.valid ha i))
    (fun j => (B.trial j).speed) B.speed B.speed_ae
  filter_upwards [(B.translated ha hn).speed_ae,ae_all_iff.mpr h] with t ht he
  rw [ht,mean]
  let F (i : Fin n) (j : Fin B.n) :=
    ((B.trial j).stretch (Slide.clock (Slide.valid ha i))
      (Eventually.of_forall fun _ => Slide.positive _ _)).speed t
  refine (Slide.avg_pair F).trans ?_
  simp only [F,Trial.speed_stretch,Slide.mean,Slide.transport]
  simp only [he,Slide.mean]

end Batch

end RegularCapacity.Pulse
end
