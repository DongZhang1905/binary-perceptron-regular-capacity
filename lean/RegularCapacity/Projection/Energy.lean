import RegularCapacity.Projection.Plateau
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.Positivity

/-!
# Physical time and the energy of a martingale test

P and Q are the two clock speeds. The time variable is integrated
against a finite measure, typically Lebesgue measure on the clock
interval. The cumulative formulas are part of the clock data.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Projection

open MeasureTheory Filter Topology

open scoped InnerProductSpace

variable {μ : Measure ℝ} [IsFiniteMeasure μ]
variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J]

structure Clock (μ : Measure ℝ) where
  p₀ : ℝ
  P : ℝ → ℝ
  Q : ℝ → ℝ
  t : ℝ → ℝ
  start : 0 ≤ p₀
  physical : ∀ x, 0 ≤ P x
  reference : ∀ x, 0 ≤ Q x
  intP : Integrable P μ
  intQ : Integrable Q μ
  ends : p₀ + (∫ x, P x ∂μ) = 1
  total : (∫ x, Q x ∂μ) = 1
  time : Measurable t
  dominated : ∀ x, through μ Q x ≤ t x

variable (C : Clock μ)

def Clock.p (x : ℝ) := C.p₀+before μ C.P x
def Clock.q (x : ℝ) := through μ C.Q x

omit [IsFiniteMeasure μ] in
theorem Clock.nonneg (x : ℝ) : 0 ≤ C.p x :=
  add_nonneg C.start (integral_nonneg C.physical)

structure Moments (M z : ℝ → J) (e : ℝ) where
  h₀ : ℝ
  initial : 0 ≤ h₀
  response : Integrable (fun x => C.Q x*‖z x‖^2) μ
  isometry : ∀ x, ‖M x‖^2 = h₀+through μ (fun y => C.Q y*‖z y‖^2) x
  terminal : h₀+(∫ x, C.Q x*‖z x‖^2 ∂μ) ≤ e

variable {C} {M z : ℝ → J} {e : ℝ}

def dualEnergy (C : Clock μ) (M z : ℝ → J) (x : ℝ) :=
  C.P x*‖M x‖^2 + C.p x*(C.Q x*‖z x‖^2)

omit [InnerProductSpace ℝ J] in
theorem Moments.energy (h : Moments C M z e) :
    Integrable (dualEnergy C M z) μ ∧ (∫ x, dualEnergy C M z x ∂μ) ≤ e := by
  have hi := cumulative C.intP h.response C.p₀ h.h₀
  dsimp only at hi
  have he : dualEnergy C M z = fun x =>
      C.P x*(h.h₀+through μ (fun y => C.Q y*‖z y‖^2) x) +
      (C.p₀+before μ C.P x)*(C.Q x*‖z x‖^2) := by
    funext x
    rw [dualEnergy,h.isometry,Clock.p]
  rw [he]
  refine ⟨hi.1,hi.2.le.trans ?_⟩
  rw [C.ends,one_mul]
  exact (sub_le_self _ (mul_nonneg C.start h.initial)).trans h.terminal

theorem Moments.no_response (h : Moments C M z e) {r : ℝ}
    (hz : ∀ x, C.q x ≤ r → M x = 0) :
    ∀ᵐ x ∂μ, C.t x ≤ r → (√(C.Q x)) • z x = 0 := by
  have hn (x) : 0 ≤ C.Q x*‖z x‖^2 := mul_nonneg (C.reference _) (sq_nonneg _)
  have hu := through_zero_on h.response hn (measurableSet_le C.time
    (measurable_const (a := r))) (by
      intro x hx
      have he := h.isometry x
      rw [hz x ((C.dominated x).trans hx),norm_zero,zero_pow (by norm_num)] at he
      linarith [h.initial])
  filter_upwards [hu] with x hx
  intro ht
  rcases mul_eq_zero.mp (hx ht) with hq|hz'
  · rw [hq,Real.sqrt_zero,zero_smul]
  · rw [norm_eq_zero.mp (sq_eq_zero_iff.mp hz'),smul_zero]

end RegularCapacity.Projection
end
