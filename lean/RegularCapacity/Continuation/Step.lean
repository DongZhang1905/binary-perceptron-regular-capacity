import RegularCapacity.Continuation.Center
import RegularCapacity.Innovation.Past

/-!
# Pairings with the rescaled predictable rectangles
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Continuation.Anchor

open MeasureTheory Filter Topology Set
open ProbabilityTheory Stochastic MathFin.ItoIntegralL2 Predictable
open scoped InnerProductSpace Real
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {B : NNReal → Ω → ℝ} {H : IsPreBrownianReal B μ}
variable {s t a b : NNReal} {D : Lp ℝ 2 μ} {P : Columns.Path}
variable (d : Anchor H) {A : Set Ω}
open Projection RegularCapacity.Positive Bridge Brownian

theorem unscaled (hs : s ≤ t) (ht : t ≤ 1) (ha : MeasurableSet[d.joint s] A) :
    ∃ (V : Lp ℝ 2 μ) (E : Set Ω), MeasurableSet[info H (d.clock s)] E ∧
      ⇑V =ᵐ[μ] E.indicator (delta H (d.clock s) (d.clock t)) ∧
      Innovation.Local H (d.clock s) (d.clock t) V ∧
      Innovation.J d.brownian (block μ hs ht ha) = d.k • V := by
  obtain ⟨E,hE,he⟩ := d.observed ha
  have hG := (Brownian.motion H).isGaussianProcess
  have hm : MemLp (delta H (d.clock s) (d.clock t)) 2 μ := hG.hasGaussianLaw_sub.memLp_two
  have hi := hm.indicator ((info_le H _ _ hE).nullMeasurableSet)
  let V := hi.toLp _
  have hv : ⇑V =ᵐ[μ] E.indicator (delta H (d.clock s) (d.clock t)) := hi.coeFn_toLp
  refine ⟨V,E,hE,hv,Innovation.local_of_block H (d.increasing.monotone hs) hE hv,?_⟩
  apply Lp.ext
  refine (Innovation.step d.brownian hs ht ha).trans ?_
  filter_upwards [he,hv,Lp.coeFn_smul d.k V,coincide H (d.clock t),
    coincide H (d.clock s)] with ω hw hx hy ht' hs'
  have hk := congrFun (d.increment s t) ω
  rw [Pi.sub_apply,ht',hs'] at hk
  rw [hy,Pi.smul_apply,smul_eq_mul,hx]
  by_cases h : ω ∈ A
  · rw [indicator_of_mem h,indicator_of_mem (hw.mp h)]
    exact hk
  rw [indicator_of_notMem h,indicator_of_notMem (mt hw.mpr h),mul_zero]

omit [IsProbabilityMeasure μ] in
theorem pairing {V : Lp ℝ 2 μ} (h : Innovation.Local H (d.clock s) (d.clock t) V)
    (D : Lp ℝ 2 μ) :
    ⟪d.correction D,d.k • V⟫_ℝ = d.k^2 * ⟪D,V⟫_ℝ := by
  rw [correction,Past.residual,real_inner_smul_left,real_inner_smul_right,inner_sub_left,
    h.earlier (d.after s),sub_zero,sq,mul_assoc]

theorem bounded (hd : Tightness.Optimum (RegularCapacity.Positive.natural H) (endpoint H) P D) :
    ∀ᵐ z ∂d.ν, d.v D z ∈ Icc (-1:ℝ) 0 := by
  apply Predictable.bounds
  intro s t hs ht A ha
  obtain ⟨V,E,hE,hv,h,he⟩ := d.unscaled hs.le ht ha
  obtain ⟨hl,hu⟩ := Response.optimal_event H hd (d.increasing hs) (d.within ht) hE hv
  rw [v,Innovation.inner,← Innovation.norm d.brownian (block μ hs.le ht ha),he,
    d.pairing h,norm_smul,Real.norm_of_nonneg d.norm_pos.le,mul_pow]
  constructor
  · simpa only [mul_neg] using mul_le_mul_of_nonneg_left hl (sq_nonneg d.k)
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hu

theorem sigma_bound (hd : Tightness.Optimum (RegularCapacity.Positive.natural H) (endpoint H) P D) :
    ∀ᵐ z ∂d.ν, d.sigma D z ∈ Icc (0:ℝ) 1 := by
  let : MeasurableSpace (NNReal × Ω) := d.joint.predictable
  filter_upwards [d.bounded hd,d.one_eq,Lp.coeFn_add d.one (d.v D)] with z hz h₁ h₂
  rw [sigma,h₂,Pi.add_apply,h₁]
  exact ⟨by linarith [hz.1],by linarith [hz.2]⟩

end RegularCapacity.Continuation.Anchor
end
