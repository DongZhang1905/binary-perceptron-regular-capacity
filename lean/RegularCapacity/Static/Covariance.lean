import RegularCapacity.Static.Truncation

/-!
# Continuity of covariance despite the unbounded Gaussian coordinate
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Static

open MeasureTheory Filter Topology Set
open Columns
open Smoothing (normal)
variable {M N : Columns.Law} {a b t : ℝ}

theorem cov_cont : Continuous (cov (M := M)) := by
  apply continuous_iff_continuousAt.2
  intro q
  apply Metric.tendsto_nhds.2
  intro ε he
  let a := (ε/4)⁻¹
  have ha : 0 < a := by unfold a; positivity
  have hc := (bounded (M := M) (trunc_cont a) (trunc_bound ha)).tendsto q
  filter_upwards [Metric.tendsto_nhds.1 hc (ε/4) (by positivity)] with r hr
  have h₁ := estimate q ha
  have h₂ := estimate r ha
  rw [Real.dist_eq,abs_lt] at hr
  rw [Real.dist_eq,abs_lt]
  simp only [a,inv_inv,abs_le] at h₁ h₂
  unfold a at hr
  constructor <;> linarith

theorem mean_mix (q : Plan M) {f g : Pair → ℝ} (hf : Continuous f) (hg : Continuous g) (a b : ℝ) :
    mean q (fun p => a*f p+b*g p) = a*mean q f+b*mean q g := by
  unfold mean
  rw [integral_add ((xy_integrable q hf).const_mul _) ((xy_integrable q hg).const_mul _),
    integral_const_mul,integral_const_mul]

theorem price_mix (N : Columns.Law) {p r : ℝ → ℝ} (hp : Continuous p) (hr : Continuous r) (a b : ℝ) :
    N.eval (fun y => a*p y+b*r y) = a*N.eval p+b*N.eval r := by
  unfold Law.eval
  rw [integral_add ((N.integrable hp).const_mul _) ((N.integrable hr).const_mul _),
    integral_const_mul,integral_const_mul]

end RegularCapacity.Static
end
