import RegularCapacity.Carry.Maximum
import RegularCapacity.Carry.Monotone

/-!
# Real-time rate identities and the total budget at every maximum
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Carry

open MeasureTheory Filter Topology Set
open ProbabilityTheory Projection RegularCapacity.Positive Brownian
open scoped InnerProductSpace
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {B : NNReal → Ω → ℝ} (H : IsPreBrownianReal B μ)
variable {D W : Lp ℝ 2 μ} {P : Columns.Path} {s t : NNReal}
open Bridge
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM MathFin.FilteredIto.CommonPredictable
open Stochastic
open MathFin.ItoIntegralProcessGeneral
variable {f : Integrand H}
variable {x a : ℝ}

open Tightness

theorem optimum_of_feasible (hc : Feasible H Canonical.value P x f) :
    Optimum (natural H) (endpoint H) P (correction H x f) := by
  obtain ⟨ha,hb,hd⟩ := (equivalence H).mp hc
  refine ⟨ha,hb,?_⟩
  rwa [Canonical.same_value]

theorem mean (x : ℝ) (f : Integrand H) :
    (∫ ω, correction H x f ω ∂μ) = x := by
  have he : ⇑(correction H x f) =ᵐ[μ] fun ω => x + ito H f ω := by
    filter_upwards [Lp.coeFn_add (Lp.const 2 μ x) (ito H f),Lp.coeFn_const 2 μ x] with ω hx hy
    rw [correction,hx,Pi.add_apply,hy]
    rfl
  rw [integral_congr_ae he,integral_add (integrable_const _)
    ((Lp.memLp (ito H f)).integrable (by norm_num)),ito,integral_itoIntegralCLM]
  simp

theorem represented (x : ℝ) (f : Integrand H) : Represents H (correction H x f) f := by
  rw [Represents,mean]
  exact (Lp.coeFn_add _ _).trans ((Lp.coeFn_const _ _ _).add EventuallyEq.rfl)

theorem row_identity (x : ℝ) (f : Integrand H) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    row H (correction H x f) r = Slack.tail (rate H Canonical.value f) r := by
  rw [row,Canonical.same_value,residual_identity H x _ f hr,Slack.tail,
    intervalIntegral.integral_of_le hr.2]

theorem derivative (x : ℝ) (f : Integrand H) :
    ∀ᵐ r ∂volume, r ∈ Ioo (0:ℝ) 1 →
      HasDerivAt (row H (correction H x f)) (-(rate H Canonical.value f r)) r := by
  filter_upwards [Slack.tail_deriv_ae (integrable H Canonical.value f)] with r hr
  intro h
  apply (hr ⟨h.1.le,h.2.le⟩).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds h.1 h.2] with t ht
  exact row_identity H x f ⟨ht.1.le,ht.2.le⟩

theorem exact_total (hc : Feasible H Canonical.value P x f) :
    Canonical.value*x^2 + (∫ u in Ioc (0:ℝ) 1, rate H Canonical.value f u) =
      capacityAt P.h 0 := by
  have he := (optimum_of_feasible H hc).total H (revealed H) (endpoint_ae H)
  rw [Canonical.same_value,total_identity] at he
  exact he

end RegularCapacity.Carry
end
