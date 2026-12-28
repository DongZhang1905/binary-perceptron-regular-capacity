import RegularCapacity.Pulse.Moments
import RegularCapacity.Slide.Riemann

/-!
# Transport of a sign by a change of driver preserving its final information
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

namespace Trial
variable (T : Trial μ)

def recode (J : Space →ₗᵢ[ℝ] Space)
    (he : (Bridge.filtration (Noise.valid T.valid J)).space 1 =
      (Bridge.filtration T.valid).space 1) : Trial μ where
  path := Noise.driver T.valid J
  valid := Noise.valid T.valid J
  X := T.X
  known := he.symm ▸ T.known
  sign := T.sign
  centered := T.centered

theorem recode_speed (J : Space →ₗᵢ[ℝ] Space) (he)
    (hj : Function.Surjective J) : J (T.recode J he).speed = T.speed := by
  apply sub_eq_zero.mp
  apply Noise.zero
  intro t _
  obtain ⟨u,hu⟩ := hj (head t)
  rw [inner_sub_left,← hu,J.inner_map_map,(T.recode J he).cov,T.cov]
  change ⟪T.X,Noise.integrate (Noise.valid T.valid J) u⟫_ℝ - _ = 0
  rw [Noise.transform,sub_self]

theorem recode_state (J : Space →ₗᵢ[ℝ] Space) (he)
    (hp : (Bridge.filtration (Noise.valid T.valid J)).space s =
      (Bridge.filtration T.valid).space t) :
    (T.recode J he).state s = T.state t := Warp.same_projection hp T.X

variable (C : Clock) (hp : ∀ᵐ t ∂timeMeasure, 0 < C.d t)
include hp

theorem end_eq : (Bridge.filtration (Noise.valid T.valid C.embed)).space 1 =
      (Bridge.filtration T.valid).space 1 := by
  have he := Warp.past T.valid C hp (right_mem_Icc.mpr zero_le_one)
  rwa [C.finish] at he

def normalize := T.recode C.embed (T.end_eq C hp)

theorem state_normalize (ht : t ∈ Icc (0:ℝ) 1) :
    (T.normalize C hp).state (C.time t) = T.state t :=
  T.recode_state _ _ (Warp.past T.valid C hp ht)

theorem speed_normalize : C.embed (T.normalize C hp).speed = T.speed :=
  T.recode_speed _ _ (C.onto_embed hp)

theorem clock_normalize (ht : t ∈ Icc (0:ℝ) 1) :
    (T.normalize C hp).clock.time (C.time t) = T.clock.time t := by
  rw [← (T.normalize C hp).energy (C.range t),T.state_normalize C hp ht,T.energy ht]

end Trial

end RegularCapacity.Pulse
end

/-!
# The inverse isometry places the sign on a prescribed input clock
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

namespace Trial
variable (T : Trial μ)

variable (C : Clock) (hp : ∀ᵐ t ∂timeMeasure, 0 < C.d t)

def inverse : Space →ₗᵢ[ℝ] Space :=
  (LinearIsometryEquiv.ofSurjective C.embed (C.onto_embed hp)).symm.toLinearIsometry

theorem inverse_embed (u : Space) : inverse C hp (C.embed u) = u :=
  (LinearIsometryEquiv.ofSurjective C.embed (C.onto_embed hp)).symm_apply_apply u

theorem embed_inverse (u : Space) : C.embed (inverse C hp u) = u :=
  (LinearIsometryEquiv.ofSurjective C.embed (C.onto_embed hp)).apply_symm_apply u

theorem inverse_past (ht : t ∈ Icc (0:ℝ) 1) :
    (Bridge.filtration (Noise.valid T.valid (inverse C hp))).space t =
      (Bridge.filtration T.valid).space (C.time t) := by
  apply le_antisymm
  · apply Noise.past_le T.valid _ ht.2 (C.range t)
    intro r hr
    apply C.reflects_initial
    rw [embed_inverse]
    filter_upwards [Noise.head_early r] with x hx
    exact fun h => hx (hr.2.trans_lt h)
  apply Noise.past_ge T.valid _ (C.range t).2 ht
  intro r hr
  refine ⟨C.embed (head r),C.embed_initial _ ?_,inverse_embed _ _ _⟩
  filter_upwards [Noise.head_early r] with x hx
  exact fun h => hx (hr.2.trans_lt h)

theorem last_inverse : (Bridge.filtration (Noise.valid T.valid (inverse C hp))).space 1 =
      (Bridge.filtration T.valid).space 1 := by
  have he := T.inverse_past C hp (right_mem_Icc.mpr zero_le_one)
  rwa [C.finish] at he

def stretch := T.recode (inverse C hp) (T.last_inverse C hp)

theorem state_stretch (ht : t ∈ Icc (0:ℝ) 1) :
    (T.stretch C hp).state t = T.state (C.time t) :=
  T.recode_state _ _ (T.inverse_past C hp ht)

theorem speed_stretch : (T.stretch C hp).speed = C.embed T.speed := by
  have he := T.recode_speed (inverse C hp) (T.last_inverse C hp)
    (fun u => ⟨C.embed u,inverse_embed _ _ _⟩)
  exact (embed_inverse C hp _).symm.trans (congrArg C.embed he)

theorem clock_stretch (ht : t ∈ Icc (0:ℝ) 1) :
    (T.stretch C hp).clock.time t = (Slide.move C T.clock).time t := by
  rw [← (T.stretch C hp).energy ht,T.state_stretch C hp ht,Slide.move_time,T.energy (C.range t)]

end Trial

end RegularCapacity.Pulse
end
