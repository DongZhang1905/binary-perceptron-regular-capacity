import RegularCapacity.Response.Floor

/-!
# Optimal corrections are limits of bounded path functionals with controlled response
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

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x y z : E}

theorem compare (h : ⟪x-y,0-y⟫_ℝ ≤ 0) : ‖y‖ ≤ ‖x‖ := by
  rw [zero_sub,inner_neg_right,inner_sub_left,real_inner_self_eq_norm_sq] at h
  nlinarith only [h,norm_sub_sq_real x y,sq_nonneg ‖x-y‖,norm_nonneg x]

theorem unique (h : ⟪x-y,z-y⟫_ℝ ≤ 0) (he : ‖x-z‖ ≤ ‖x-y‖) : z = y := by
  have hn := norm_sub_sq_real (x-y) (z-y)
  rw [sub_sub_sub_cancel_right] at hn
  exact sub_eq_zero.mp (norm_eq_zero.mp (by
    nlinarith only [hn,h,pow_le_pow_left₀ (norm_nonneg _) he 2,sq_nonneg ‖z-y‖]))

theorem residual (F : Past E) (r : ℝ) (h : ⟪x-y,F.predict r y-y⟫_ℝ ≤ 0) :
    ‖F.residual r y‖ ≤ ‖F.residual r x‖ := by
  have hz := ((F.space r).mem_orthogonal _).mp (F.orthogonal r y) _ (predict_mem F r x)
  apply compare
  rw [zero_sub,inner_neg_right,inner_sub_left,real_inner_self_eq_norm_sq]
  have he : ⟪F.residual r x,F.residual r y⟫_ℝ = ⟪x,F.residual r y⟫_ℝ := by
    rw [show F.residual r x = x-F.predict r x from rfl,inner_sub_left,hz,sub_zero]
  rw [he]
  rw [← neg_sub y (F.predict r y),inner_neg_right,inner_sub_left,
    show y - F.predict r y = F.residual r y from rfl,F.residual_inner] at h
  exact h

end

theorem optimal (hd : Tightness.Optimum (natural H) (endpoint H) P D) :
    D ∈ admissible H := by
  have hz : (0 : Lp ℝ 2 μ) ∈ admissible H := subset_closure (zero H)
  obtain ⟨d,hm,hn⟩ := exists_norm_eq_iInf_of_complete_convex ⟨0,hz⟩
    isClosed_closure.isComplete (convex H) D
  have he := (norm_eq_iInf_iff_real_inner_le_zero (convex H) hm).mp hn
  have ht := terminal H (D := d) fun n =>
    unique (he _ (truncate H hm n)) (distance H d hd.terminal n)
  have hr (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
      ‖(filtration H).residual r d‖ ≤ ‖(filtration H).residual r D‖ :=
    residual _ _ (he _ (predict H hm ⟨r,hr.1⟩))
  have ha := (greatest H (revealed H) (endpoint_ae H)).1.1
  have heq := hd.fixed_rows H (revealed H) (endpoint_ae H) ht (compare (he 0 hz))
    (fun r h => (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hr r h) 2)
      ha.le).trans (hd.admissible.2 r h))
  rwa [heq]

end RegularCapacity.Response
end
