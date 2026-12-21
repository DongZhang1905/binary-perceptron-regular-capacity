import RegularCapacity.Prefix.Prediction
import RegularCapacity.Flow.Lower
import RegularCapacity.Positive.Weights

/-!
# The heat interpolation up to its actual terminal law
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Prefix

open MeasureTheory Filter Topology Set
open Smoothing Start Split Columns
open scoped Real
variable {a b Q s t v : ℝ} {f U p : ℝ → ℝ}
variable (h : Data a Q f U)

def profile (f : ℝ → ℝ) (s : ℝ) := average √s √(1-s) f

theorem profile_one (f : ℝ → ℝ) : profile f 1 = f := by
  funext x
  simp [profile,Start.average]

include h in
theorem profile_zero : profile f 0 = fun _ => 0 := by
  funext x
  simp [profile,Start.average,h.centered]

def signal (h : Data a Q f U) : Flow.Signal where
  f z := f z.2
  measurable := (Poincare.continuous h.absolute).measurable.comp measurable_snd
  bound z := abs_le.mpr (h.bound z.2)

include h in
theorem profile_bound (s x : ℝ) : ‖profile f s x‖ ≤ 1 := by
  have hb : ∀ᵐ y ∂normal, ‖f (√s*x+√(1-s)*y)‖ ≤ 1 :=
    Eventually.of_forall fun y => abs_le.mpr (h.bound _)
  simpa [Measure.real,profile,Start.average] using norm_integral_le_of_norm_le_const hb

include h in
theorem profile_meas (s : ℝ) : Measurable (profile f s) := by
  apply Bridge.meas_marginal normal (f := f ∘ combination √s √(1-s))
  exact (Poincare.continuous h.absolute).measurable.comp (by unfold combination; fun_prop)

include h in
theorem profile_cont (x : ℝ) : Continuous (fun s => profile f s x) := by
  have hc := Poincare.continuous h.absolute
  refine continuous_iff_continuousAt.mpr fun s => continuousAt_of_dominated
    (F := fun t y => f (√t*x+√(1-t)*y))
    (Eventually.of_forall fun t => (hc.comp (by fun_prop)).aestronglyMeasurable)
    (Eventually.of_forall fun _ => Eventually.of_forall fun _ => abs_le.mpr (h.bound _))
    (integrable_const (1:ℝ)) (Eventually.of_forall fun y => ?_)
  exact (hc.comp (by fun_prop)).continuousAt

def state (h : Data a Q f U) (s : ℝ) : Law :=
  Flow.maps normal (profile_meas h s) (Eventually.of_forall (profile_bound h s))

theorem state_eval (hp : Continuous p) (s : ℝ) :
    (state h s).eval p = ∫ x, p (profile f s x) ∂normal :=
  Flow.maps_eval _ _ hp

theorem state_cont (hp : Continuous p) : Continuous fun s => (state h s).eval p := by
  obtain ⟨C,_,hb⟩ := Flow.within hp
  simp only [state_eval h hp]
  refine continuous_iff_continuousAt.mpr fun s => continuousAt_of_dominated
    (F := fun t x => p (profile f t x))
    (Eventually.of_forall fun t => (hp.measurable.comp (profile_meas h t)).aestronglyMeasurable)
    (Eventually.of_forall fun t => Eventually.of_forall fun x => hb _ (profile_bound h t x))
    (integrable_const C) (Eventually.of_forall fun x => ?_)
  exact (hp.comp (profile_cont h x)).continuousAt

theorem state_moment (s : ℝ) : (state h s).moment = clock f s :=
  state_eval h (p := fun x : ℝ => x^2) (by fun_prop) s

end RegularCapacity.Prefix
end
