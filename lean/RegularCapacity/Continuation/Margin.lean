import RegularCapacity.Continuation.Center

/-!
# Terminal positivity after projection and rescaling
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

def Matches (D : Lp ℝ 2 μ) :=
  d.Y =ᵐ[μ] fun ω => d.k * (path H d.q ω + (filtration H).predict d.q D ω)

omit [IsProbabilityMeasure μ] in
theorem matches_mem (he : d.Matches D) : MemLp d.Y 2 μ :=
  (((((motionPath H).isGaussianProcess.hasGaussianLaw_eval d.q).memLp_two.add
    (Lp.memLp ((filtration H).predict d.q D))).const_mul d.k).ae_eq he.symm)

omit [IsProbabilityMeasure μ] in
theorem before_projection (he : d.Matches D) :
    (d.Y + d.W 1 + ⇑(d.correction D)) =ᵐ[μ] fun ω => d.k * (endpoint H ω + D ω) := by
  filter_upwards [he,d.correction_eq D, (H.mk_ae_eq 1).trans (endpoint_ae H).symm] with ω h₁ h₂ h₃
  rw [Pi.add_apply,Pi.add_apply,h₁,h₂,W,d.clock_one]
  rw [show path H 1 ω = endpoint H ω from h₃]
  ring

theorem terminal (he : d.Matches D) (hd : ∀ᵐ ω ∂μ, 0 ≤ endpoint H ω + D ω) :
    ∀ᵐ ω ∂μ, 0 ≤ d.Y ω + Innovation.J d.brownian (d.sigma D) ω := by
  have hp : (0 : Ω → ℝ) ≤ᵐ[μ] (d.Y + d.W 1 + ⇑(d.correction D)) := by
    filter_upwards [d.before_projection he,hd] with ω hx hy
    exact (mul_nonneg d.norm_pos.le hy).trans hx.ge
  have hi : Integrable (d.Y + d.W 1) μ := ((d.matches_mem he).integrable
    (by norm_num : (1:ENNReal) ≤ 2)).add ((d.motion.isGaussianProcess.hasGaussianLaw_eval 1).integrable)
  have hm : StronglyMeasurable[d.joint 1] (d.Y + d.W 1) :=
    ((d.Y_meas 1).add (d.adapted 1)).stronglyMeasurable
  have hx := condExp_add hi ((Lp.memLp (d.correction D)).integrable
    (by norm_num : (1:ENNReal) ≤ 2)) (d.joint 1)
  rw [condExp_of_stronglyMeasurable (d.joint.le _) hm hi] at hx
  filter_upwards [condExp_nonneg (m := d.joint 1) hp,hx,d.integral_eq D] with ω h₁ h₂ h₃
  rw [h₂,Pi.add_apply,Pi.add_apply,Pi.zero_apply,add_assoc] at h₁
  rwa [h₃]

end RegularCapacity.Continuation.Anchor
end
