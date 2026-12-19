import RegularCapacity.Carry.Formula

/-!
# The mean and the entire family of remaining time constraints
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

open Remaining

def correction (x : ℝ) (f : Integrand H) := Lp.const 2 μ x + ito H f

def rate (a : ℝ) (f : Integrand H) (t : ℝ) := a * density H f t

structure Feasible (a : ℝ) (P : Columns.Path) (x : ℝ) (f : Integrand H) : Prop where
  full : Columns.Full P
  terminal : ∀ᵐ ω ∂μ, 0 ≤ x + path H 1 ω + ito H f ω
  total : a*x^2 + (∫ u in Ioc (0:ℝ) 1, rate H a f u) ≤ capacityAt P.h 0
  remaining : ∀ t ∈ Icc (0:ℝ) 1, (∫ u in Ioc t 1, rate H a f u) ≤ capacityAt P.h t

theorem total_identity (x a : ℝ) (f : Integrand H) :
    a*‖correction H x f‖^2 = a*x^2 + ∫ u in Ioc (0:ℝ) 1, rate H a f u := by
  rw [correction,norm_add_sq_real,inner_const,Stochastic.norm,
    Lp.norm_const 2 μ x (by norm_num),total H f]
  simp only [probReal_univ,Real.one_rpow,mul_one,Real.norm_eq_abs,sq_abs,rate,
    integral_const_mul,mul_zero,add_zero,mul_add]

theorem residual_identity (x a : ℝ) (f : Integrand H) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    a*‖(filtration H).residual r (correction H x f)‖^2 =
      ∫ u in Ioc r 1, rate H a f u := by
  have hm : Lp.const 2 μ x ∈ (filtration H).space r :=
    mem_lpMeas_iff_aestronglyMeasurable.mpr
      (stronglyMeasurable_const.aestronglyMeasurable.congr (Lp.coeFn_const _ _ _).symm)
  have he : (filtration H).residual r (correction H x f) =
      (filtration H).residual r (ito H f) := by
    rw [correction,Past.residual,Past.residual,Past.predict,Past.predict,map_add,
      Submodule.starProjection_eq_self_iff.mpr hm,add_sub_add_left_eq_sub]
  rw [he]
  let u : NNReal := ⟨r,hr.1⟩
  have hu : u ≤ 1 := NNReal.coe_le_coe.mp (by rw [NNReal.coe_one]; exact hr.2)
  unfold rate
  rw [integral_const_mul]
  exact congrArg (a * ·) (remaining_energy H hu f)

theorem terminal_identity (x : ℝ) (f : Integrand H) :
    (∀ᵐ ω ∂μ, 0 ≤ endpoint H ω + correction H x f ω) ↔
      (∀ᵐ ω ∂μ, 0 ≤ x + path H 1 ω + ito H f ω) := by
  apply Filter.eventually_congr
  filter_upwards [Lp.coeFn_add (Lp.const 2 μ x) (ito H f),Lp.coeFn_const 2 μ x,
    (endpoint_ae H).trans (H.mk_ae_eq 1).symm] with ω h₁ h₂ h₃
  simp only [correction,h₁,h₂,Pi.add_apply,h₃,path,Function.const_apply,
    add_left_comm,add_assoc]

theorem equivalence :
    Feasible H a P x f ↔ Columns.Full P ∧ (∀ᵐ ω ∂μ, 0 ≤ endpoint H ω + correction H x f ω) ∧
      Within (filtration H) a (capacityAt P.h 0) (capacityAt P.h) (correction H x f) := by
  rw [terminal_identity,Within,total_identity]
  constructor
  · intro h
    exact ⟨h.full,h.terminal,h.total,fun _ hr =>
      (residual_identity H _ _ _ hr).le.trans (h.remaining _ hr)⟩
  rintro ⟨hc,hd,ht,hr⟩
  exact ⟨hc,hd,ht,fun _ hu => (residual_identity H _ _ _ hu).ge.trans (hr _ hu)⟩

end RegularCapacity.Carry
end
