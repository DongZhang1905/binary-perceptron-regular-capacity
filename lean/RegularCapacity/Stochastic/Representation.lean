import RegularCapacity.Stochastic.Block
import RegularCapacity.Canonical.Transfer
import MathFin.Probability.Brownian.MartingaleRepresentation

/-!
# Brownian representation with sharp pointwise bounds for the optimal correction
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
open Predictable
open MathFin.ItoIntegralProcessGeneral
variable {f : Integrand H}

def Represents (D : Lp ℝ 2 μ) (f : Integrand H) :=
  ⇑D =ᵐ[μ] fun ω => (∫ x, D x ∂μ) + ito H f ω

theorem represents (hd : Tightness.Optimum (natural H) (endpoint H) P D) :
    ∃! f : Integrand H, Represents H D f := by
  have hm := Canonical.terminal (pos H) hd.admissible
  have he : (filtration H).predict (↑(1 : NNReal)) D = D := by
    rw [NNReal.coe_one]
    exact Submodule.starProjection_eq_self_iff.mpr hm
  have ha := predict_eq H 1 D
  rw [he] at ha
  exact MathFin.exists_itoIntegral_representation (motionPath H)
    H.measurable_mk H.continuous_mk 1 D
    (stronglyMeasurable_condExp.aestronglyMeasurable.congr ha.symm)

theorem eq_sum (hf : Represents H D f) :
    D = Lp.const 2 μ (∫ x, D x ∂μ) + ito H f := by
  apply Lp.ext
  filter_upwards [hf,Lp.coeFn_const 2 μ (∫ x, D x ∂μ),
    Lp.coeFn_add (Lp.const 2 μ (∫ x, D x ∂μ)) (ito H f)] with ω he hx hy
  simp only [he,hy,Pi.add_apply,hx,Function.const_apply]

theorem inner_const (x : ℝ) (f : Integrand H) :
    ⟪Lp.const 2 μ x,ito H f⟫_ℝ = 0 := by
  rw [Response.pairing (Lp.coeFn_const _ _ _) .rfl]
  simp only [Function.const_apply,integral_const_mul,ito,
    integral_itoIntegralCLM,mul_zero]

theorem test_inner (hf : Represents H D f) (g : Integrand H) :
    ⟪D,ito H g⟫_ℝ = ⟪f,g⟫_ℝ := by
  rw [eq_sum H hf,inner_add_left,inner_const,zero_add,scalar]

theorem bounded (hd : Tightness.Optimum (natural H) (endpoint H) P D)
    (hf : Represents H D f) : ∀ᵐ z ∂ν H, f z ∈ Icc (-1:ℝ) 0 := by
  apply Predictable.bounds
  intro s t hs ht A ha
  obtain ⟨E,he,hw⟩ := event_transfer H hs.le ht ha
  have hx := Response.optimal_event H hd hs ht he hw
  rw [norm,test_inner H hf] at hx
  exact hx

theorem optimal (hd : Tightness.Optimum (natural H) (endpoint H) P D) :
    ∃! f : Integrand H, Represents H D f ∧ ∀ᵐ z ∂ν H, 1 + f z ∈ Icc (0:ℝ) 1 := by
  obtain ⟨f,hf,hu⟩ := represents H hd
  refine ⟨f,⟨hf,?_⟩,fun g hg => hu g hg.1⟩
  filter_upwards [bounded H hd hf] with z hz
  exact ⟨by linarith [hz.1],by linarith [hz.2]⟩

end RegularCapacity.Stochastic
end
