import RegularCapacity.Smoothing.Variance

/-!
# A Gaussian difference quotient with a uniform integrable majorant
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Smoothing

open MeasureTheory Filter Topology Set
open ProbabilityTheory Projection Bridge Polarization
variable {x y s t q v : ℝ} {f g U : ℝ → ℝ}
variable {K : NNReal}

def quotient (f : ℝ → ℝ) (v : ℝ) (z : ℝ × ℝ) :=
  (f (center v z.1+v*z.2)-f (center v z.1))/v

theorem measurable_quotient (hf : Measurable f) (v : ℝ) : Measurable (quotient f v) := by
  unfold quotient center
  fun_prop

theorem quotient_le (hf : LipschitzWith K f) (v : ℝ) (z : ℝ × ℝ) :
    ‖quotient f v z‖ ≤ K * |z.2| := by
  by_cases hv : v = 0
  · simp [quotient,hv,mul_nonneg K.coe_nonneg (abs_nonneg _)]
  rw [quotient,Real.norm_eq_abs,abs_div,div_le_iff₀ (abs_pos.mpr hv)]
  have he := hf.dist_le_mul (center v z.1+v*z.2) (center v z.1)
  rw [Real.dist_eq,Real.dist_eq,add_sub_cancel_left,abs_mul] at he
  linarith only [he]

theorem integrable_quotient (hf : LipschitzWith K f) (v x : ℝ) :
    Integrable (fun y => quotient f v (x,y)) normal := by
  refine (first.abs.const_mul (K:ℝ)).mono' ?_ (Eventually.of_forall fun y => quotient_le hf v (x,y))
  exact ((measurable_quotient hf.continuous.measurable _).comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable

theorem line (x y : ℝ) : HasDerivAt (fun v => center v x+v*y) y 0 := by
  have h := (((hasDerivAt_id' (0:ℝ)).pow 2).const_sub 1).sqrt (by norm_num)
  simpa [center] using (h.mul_const x).fun_add ((hasDerivAt_id' (0:ℝ)).mul_const y)

theorem quotient_limit (hd : DifferentiableAt ℝ f x) (y : ℝ) :
    Tendsto (fun v => quotient f v (x,y)) (𝓝[>] 0) (𝓝 (deriv f x*y)) := by
  have h (z : ℝ) :
      HasDerivAt (fun v => f (center v x+v*z)) (deriv f x*z) (0:ℝ) := by
    exact hd.hasDerivAt.comp_of_eq 0 (line x z) (by simp [center])
  have h₀ := ((h y).fun_sub (h 0)).tendsto_slope_zero.mono_left
    (nhdsWithin_mono (0:ℝ) (show Ioi (0:ℝ) ⊆ {0}ᶜ from fun _ h => ne_of_gt h))
  simpa only [quotient,zero_add,zero_mul,mul_zero,add_zero,sub_self,
    sub_zero,smul_eq_mul,div_eq_inv_mul] using h₀

end RegularCapacity.Smoothing
end
