import RegularCapacity.Stochastic.Density
import RegularCapacity.Split.Necessary

/-!
# The same predictable process enforces strict slack before the switch and equality afterwards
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

theorem row_integral (hd : Tightness.Optimum (natural H) (endpoint H) P D)
    (hf : Represents H D f) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    row H D x = Canonical.value * Slack.tail (power H f) x := by
  let u : NNReal := ⟨x,hx.1⟩
  have hu : u ≤ 1 := NNReal.coe_le_coe.mp (by rw [NNReal.coe_one]; exact hx.2)
  have he := terminal_energy H hd hu hf
  rw [band_real H hu le_rfl hd hf,Canonical.same_value H,NNReal.coe_one] at he
  exact he

theorem rate (hd : Tightness.Optimum (natural H) (endpoint H) P D)
    (hf : Represents H D f) :
    ∀ᵐ x ∂volume, x ∈ Ioo (0:ℝ) 1 →
      Midpoint.rate H D x = Canonical.value * power H f x := by
  filter_upwards [Slack.tail_deriv_ae (power_integrable H f)] with x hx
  intro h
  have hd' : HasDerivAt (row H D) (Canonical.value * -power H f x) x := by
    apply ((hx ⟨h.1.le,h.2.le⟩).const_mul Canonical.value).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds h.1 h.2] with u hu
    exact row_integral H hd hf ⟨hu.1.le,hu.2.le⟩
  rw [Midpoint.rate,hd'.deriv,mul_neg,neg_neg]

theorem switch {q : NNReal} {g U : ℝ → ℝ} (hi : Split.Initialization H P D q g U)
    (hf : Represents H D f) :
    ∀ᵐ x ∂volume, (x ∈ Ioo (0:ℝ) q → Canonical.value * power H f x < P.h x ^ 2) ∧
      (x ∈ Ioo (q:ℝ) 1 → Canonical.value * power H f x = P.h x ^ 2) := by
  filter_upwards [hi.rates,rate H hi.optimum hf] with x hx he
  have hq := hi.tests.range
  constructor
  · intro h
    rw [← he ⟨h.1,h.2.trans hq.2⟩]
    exact hx.1 h
  intro h
  rw [← he ⟨hq.1.trans h.1,h.2⟩]
  exact hx.2 h

theorem attained :
    ∃ P D q g U, ∃ f : Integrand H, Split.Initialization H P D q g U ∧
      Represents H D f ∧ (∀ᵐ z ∂ν H, f z ∈ Icc (-1:ℝ) 0) ∧
      ∀ᵐ x ∂volume, (x ∈ Ioo (0:ℝ) q → Canonical.value * power H f x < P.h x ^ 2) ∧
        (x ∈ Ioo (q:ℝ) 1 → Canonical.value * power H f x = P.h x ^ 2) := by
  obtain ⟨P,D,q,g,U,hi⟩ := Split.attained H
  obtain ⟨f,hf,_⟩ := represents H hi.optimum
  exact ⟨P,D,q,g,U,f,hi,hf,bounded H hi.optimum hf,switch H hi hf⟩

end RegularCapacity.Stochastic
end
