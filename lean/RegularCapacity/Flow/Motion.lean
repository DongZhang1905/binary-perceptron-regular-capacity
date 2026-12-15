import RegularCapacity.Flow.Bounds

/-!
# Differentiation along a partially observed Gaussian input
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Flow

open MeasureTheory Filter Topology Set
open ProbabilityTheory Heat Columns
open Smoothing (normal)
open scoped Real
variable {t s x y g d : ℝ} {f : ℝ → ℝ}

def position (f : ℝ → ℝ) (t g : ℝ) := conv k f (1-t) (√t*g)
def diffusion (f : ℝ → ℝ) (t g : ℝ) := conv kx f (1-t) (√t*g)
def curvature (f : ℝ → ℝ) (t g : ℝ) := conv kxx f (1-t) (√t*g)

theorem Payoff.state (h : Payoff f) (ht : t < 1) (g : ℝ) :
    ‖position f t g‖ ≤ 1 := h.value (sub_pos.mpr ht) _

theorem Payoff.space (h : Payoff f) (ht : t < 1) (g : ℝ) :
    HasDerivAt (position f t) (diffusion f t g * √t) g := by
  have hx := first h.growth (sub_pos.mpr ht) (√t*g)
  simpa only [position,diffusion,Function.comp_def,mul_one] using!
    hx.comp g ((hasDerivAt_id' g).const_mul (√t))

theorem Payoff.space₂ (h : Payoff f) (ht : t < 1) (g : ℝ) :
    HasDerivAt (diffusion f t) (curvature f t g * √t) g := by
  have hx := second h.growth (sub_pos.mpr ht) (√t*g)
  simpa only [diffusion,curvature,Function.comp_def,mul_one] using!
    hx.comp g ((hasDerivAt_id' g).const_mul (√t))

theorem smooth {p : ℝ → ℝ → ℝ → ℝ} (hp : Regular p)
    (h : Payoff f) (ht : t < 1) :
    ContinuousAt (fun z : ℝ × ℝ => conv p f (1-z.1) (√z.1*z.2)) (t,g) := by
  have hc : Continuous (fun z : ℝ × ℝ => (1-z.1,√z.1*z.2)) := by fun_prop
  exact (Heat.continuous hp h.growth (sub_pos.mpr ht) (√t*g)).comp (f := fun z : ℝ × ℝ => (1-z.1,√z.1*z.2)) (x := (t,g)) hc.continuousAt

def velocity (f : ℝ → ℝ) (t g : ℝ) :=
  diffusion f t g * g / (2*√t) - curvature f t g / 2

theorem Payoff.time (h : Payoff f) (ht : t ∈ Ioo (0:ℝ) 1) (g : ℝ) :
    HasDerivAt (fun s => position f s g) (velocity f t g) t := by
  have hu := (hasDerivAt_id' t).const_sub 1
  have hv := ((hasDerivAt_id' t).sqrt ht.1.ne').mul_const g
  have hh := chain h.growth hu hv (sub_pos.mpr ht.2)
  convert hh using 1 <;> try rfl
  unfold velocity curvature diffusion
  ring

end RegularCapacity.Flow
end
