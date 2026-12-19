import RegularCapacity.Stochastic.Energy
import RegularCapacity.Predictable.Density

/-!
# The optimal predictable square function in real time
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Stochastic

open MeasureTheory Filter Topology Set
open ProbabilityTheory Projection RegularCapacity.Positive Brownian
open scoped InnerProductSpace
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {B : NNReal → Ω → ℝ} (H : IsPreBrownianReal B μ)
variable {D W : Lp ℝ 2 μ} {P : Columns.Path} {s t : NNReal}
open Bridge
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM MathFin.FilteredIto.CommonPredictable
open MathFin.ItoIntegralProcessGeneral
variable {f : Integrand H}

abbrev reaction (f : Integrand H) := Predictable.reaction f
abbrev power (f : Integrand H) := Predictable.power f

omit [IsProbabilityMeasure μ] in
theorem reaction_range (f : Integrand H) (z : NNReal × Ω) : reaction H f z ∈ Icc (-1:ℝ) 0 :=
  Predictable.reaction_range f z

omit [IsProbabilityMeasure μ] in
theorem reaction_meas (f : Integrand H) : Measurable[(past H).predictable] (reaction H f) :=
  Predictable.reaction_meas f

theorem reaction_eq (hd : Tightness.Optimum (natural H) (endpoint H) P D)
    (hf : Represents H D f) : reaction H f =ᵐ[ν H] ⇑f :=
  Predictable.reaction_eq (bounded H hd hf)

omit [IsProbabilityMeasure μ] in
theorem reaction_sq (f : Integrand H) (z : NNReal × Ω) : ‖reaction H f z ^ 2‖ ≤ 1 :=
  Predictable.reaction_sq f z

theorem power_meas (f : Integrand H) : Measurable (power H f) := Predictable.power_meas f

theorem power_bound (f : Integrand H) (x : ℝ) : ‖power H f x‖ ≤ 1 :=
  Predictable.power_bound f x

theorem power_integrable (f : Integrand H) : IntervalIntegrable (power H f) volume 0 1 :=
  Predictable.power_integrable f

theorem band_real (hs : s ≤ t) (ht : t ≤ 1)
    (hd : Tightness.Optimum (natural H) (endpoint H) P D) (hf : Represents H D f) :
    (∫ z in Ioc s t ×ˢ (univ : Set Ω), f z^2 ∂ν H) =
      ∫ x in (s:ℝ)..(t:ℝ), power H f x :=
  Predictable.band_real hs ht (bounded H hd hf)

end RegularCapacity.Stochastic
end
