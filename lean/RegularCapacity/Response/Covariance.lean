import RegularCapacity.Response.Reflection

/-!
# Every past event gives sharp upper and lower bounds on the martingale increment pairing
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Response

open MeasureTheory Filter Topology Set
open ProbabilityTheory Projection RegularCapacity.Positive Brownian
open scoped InnerProductSpace
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {B : NNReal → Ω → ℝ} (H : IsPreBrownianReal B μ)
variable {D W : Lp ℝ 2 μ} {P : Columns.Path} {s t : NNReal}
open Bridge

omit [IsProbabilityMeasure μ] in
theorem pairing {d w : Ω → ℝ} (hd : ⇑D =ᵐ[μ] d) (hw : ⇑W =ᵐ[μ] w) :
    ⟪D,W⟫_ℝ = ∫ ω, d ω * w ω ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hd,hw] with ω he hf
  rw [he,hf,Real.inner_apply,mul_comm]

theorem simple_bound (h : s < t) (ht : t ≤ 1) (hd : D ∈ simple H)
    {E : Set (Head s)} (he : MeasurableSet E)
    (hw : ⇑W =ᵐ[μ] (hist H s ⁻¹' E).indicator (delta H s t)) :
    -‖W‖^2 ≤ ⟪D,W⟫_ℝ ∧ ⟪D,W⟫_ℝ ≤ 0 := by
  obtain ⟨p,hp,hd'⟩ := hd
  let a ω := weight E p t (erase H s t ω,delta H s t ω)
  let b ω := weight E p t (erase H s t ω,-delta H s t ω)
  let w := (hist H s ⁻¹' E).indicator (delta H s t)
  have hid : IdentDistrib a b μ μ := (reflect_law H h).comp (weight_meas he hp t)
  have ha : (⇑D * ⇑W) =ᵐ[μ] a := by
    filter_upwards [hw,hd'] with ω hx hy
    simp only [Pi.mul_apply,hx,hy,a,weight_eq H h,Function.comp_apply]
  have hi := ((Lp.memLp D).integrable_mul (Lp.memLp W)).congr ha
  have hj := hid.integrable_iff.mp hi
  have hk : Integrable (fun ω => -2 * (w ω * w ω)) μ :=
    ((MemLp.integrable_mul ((Lp.memLp W).ae_eq hw)
      ((Lp.memLp W).ae_eq hw))).const_mul _
  have hl := integral_mono hk (show Integrable (fun ω => a ω + b ω) μ from hi.add hj) (fun ω => by
    simpa only [sq,w,a,b] using (weight_bounds H h ht hp E ω).1)
  have hu := integral_nonpos (μ := μ) (f := fun ω => a ω + b ω)
    (fun ω => (weight_bounds H h ht hp E ω).2)
  have hm : ⟪D,W⟫_ℝ = ∫ ω, a ω ∂μ :=
    (pairing (D := D) (W := W) .rfl .rfl).trans (integral_congr_ae ha)
  have hn : ‖W‖^2 = ∫ ω, w ω * w ω ∂μ :=
    (real_inner_self_eq_norm_sq W).symm.trans (pairing hw hw)
  rw [integral_const_mul,integral_add hi hj,← hid.integral_eq,← hn,← hm] at hl
  rw [integral_add hi hj,← hid.integral_eq,← hm] at hu
  constructor <;> linarith only [hl,hu]

theorem event_bound (h : s < t) (ht : t ≤ 1) (hd : D ∈ admissible H)
    {A : Set Ω} (ha : MeasurableSet[info H s] A)
    (hw : ⇑W =ᵐ[μ] A.indicator (delta H s t)) :
    -‖W‖^2 ≤ ⟪D,W⟫_ℝ ∧ ⟪D,W⟫_ℝ ≤ 0 := by
  rw [info_eq] at ha
  obtain ⟨E,he,rfl⟩ := ha
  have hc : Continuous (fun d : Lp ℝ 2 μ => ⟪d,W⟫_ℝ) := continuous_id.inner continuous_const
  exact closure_minimal (t := (fun d => ⟪d,W⟫_ℝ) ⁻¹' Icc (-‖W‖^2) 0)
    (fun _ hd' => simple_bound H h ht hd' he hw) (isClosed_Icc.preimage hc) hd

theorem optimal_event (hd : Tightness.Optimum (natural H) (endpoint H) P D)
    (h : s < t) (ht : t ≤ 1) {A : Set Ω} (ha : MeasurableSet[info H s] A)
    (hw : ⇑W =ᵐ[μ] A.indicator (delta H s t)) :
    -‖W‖^2 ≤ ⟪D,W⟫_ℝ ∧ ⟪D,W⟫_ℝ ≤ 0 :=
  event_bound H h ht (optimal H hd) ha hw

end RegularCapacity.Response
end
