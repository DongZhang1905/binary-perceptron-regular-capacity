import RegularCapacity.Flow.Law

/-!
# Measurability with a random initial state
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Flow

open MeasureTheory Filter Topology Set
open ProbabilityTheory Heat Columns
open Smoothing (normal)
open scoped Real
variable {t s x y g d : ℝ}
variable {M : Law} {p : ℝ → ℝ}

structure Signal where
  f : ℝ × ℝ → ℝ
  measurable : Measurable f
  bound : ∀ z, ‖f z‖ ≤ 1

def Signal.row (F : Signal) (x y : ℝ) := F.f (x,y)

theorem Signal.payoff (F : Signal) (x : ℝ) : Payoff (F.row x) :=
  ⟨F.measurable.comp (measurable_const.prodMk measurable_id), fun _ => F.bound _⟩

def current (F : Signal) (t : ℝ) (z : ℝ × ℝ) := position (F.row z.1) t z.2
def scale (F : Signal) (t : ℝ) (z : ℝ × ℝ) := diffusion (F.row z.1) t z.2

theorem marginal {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure β)
    [SFinite μ] {p : α → β → ℝ} (hp : Measurable (fun z : α × β => p z.1 z.2)) :
    Measurable (fun x => ∫ y, p x y ∂μ) :=
  (StronglyMeasurable.integral_prod_right (f := p) hp.stronglyMeasurable).measurable

theorem measurable_state (F : Signal) : Measurable (Function.uncurry (current F)) := by
  unfold Function.uncurry current position conv
  apply marginal
  unfold k Signal.row
  have := F.measurable
  fun_prop

theorem measurable_scale (F : Signal) : Measurable (Function.uncurry (scale F)) := by
  unfold Function.uncurry scale diffusion conv
  apply marginal
  unfold kx k Signal.row
  have := F.measurable
  fun_prop

theorem state_meas (F : Signal) (t : ℝ) : Measurable (current F t) :=
  (measurable_state F).comp (f := fun z => (t,z)) (measurable_const.prodMk measurable_id)

theorem scale_meas (F : Signal) (t : ℝ) : Measurable (scale F t) :=
  (measurable_scale F).comp (f := fun z => (t,z)) (measurable_const.prodMk measurable_id)

theorem average_meas (F : Signal) (hp : Continuous p) (t : ℝ) :
    Measurable (fun x => average (F.row x) p t) :=
  marginal (p := fun x g => p (current F t (x,g))) normal (hp.measurable.comp (state_meas F t))

theorem generator_meas (F : Signal) (hp : Continuous p) (t : ℝ) :
    Measurable (fun x => generator (F.row x) p t) :=
  marginal (p := fun x g => p (current F t (x,g)) * scale F t (x,g)^2) normal
    ((hp.measurable.comp (state_meas F t)).mul ((scale_meas F t).pow_const 2))

end RegularCapacity.Flow
end
