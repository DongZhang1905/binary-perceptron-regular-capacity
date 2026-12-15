import RegularCapacity.Flow.Rotation
import RegularCapacity.Flow.Amplitude
import RegularCapacity.Polarization.Product

/-!
# The average spatial derivative is the original covariance
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Flow

open MeasureTheory Filter Topology Set
open ProbabilityTheory Heat Columns
open Smoothing (normal)
open scoped Real
variable {t s x y g d : ℝ} {f : ℝ → ℝ}

theorem axes (ht : t ∈ Icc (0:ℝ) 1) : (√t)^2+(√(1-t))^2 = 1 := by
  rw [Real.sq_sqrt ht.1,Real.sq_sqrt (sub_nonneg.mpr ht.2)]; ring

theorem Payoff.regression (h : Payoff f) {a b : ℝ} (he : a^2+b^2 = 1) :
    (∫ z, z.2 * f ((turn a b z).1) ∂normal.prod normal) = b * ∫ g, g*f g ∂normal := by
  let p := fun z : ℝ × ℝ => z.2 * f ((turn a b z).1)
  have hp : Measurable p :=
    measurable_snd.mul (h.meas.comp (turn a b).continuous.measurable.fst)
  have h₁ : Integrable (fun z : ℝ × ℝ => z.1 * f z.1) (normal.prod normal) :=
    (Smoothing.first.mul_bdd h.meas.aestronglyMeasurable (Eventually.of_forall h.bound)).comp_fst _
  have h₂ : Integrable (fun z : ℝ × ℝ => f z.1 * z.2) (normal.prod normal) :=
    (Smoothing.first.comp_snd normal).bdd_mul (h.meas.comp measurable_fst).aestronglyMeasurable
      (Eventually.of_forall fun z => h.bound z.1)
  have hx : (∫ z : ℝ × ℝ, z.1*f z.1 ∂normal.prod normal) = ∫ g, g*f g ∂normal := by
    simpa using (integral_fun_fst (μ := normal) (ν := normal) fun g => g*f g)
  have hy : (∫ z : ℝ × ℝ, f z.1*z.2 ∂normal.prod normal) = 0 := by
    simpa [Smoothing.zero] using (integral_prod_mul (μ := normal) (ν := normal) f (fun g => g))
  rw [← Polarization.pull (orthogonal he) hp.aestronglyMeasurable]
  calc
    _ = ∫ z : ℝ × ℝ, b*(z.1*f z.1)-a*(f z.1*z.2) ∂normal.prod normal := by
      apply integral_congr_ae
      refine Eventually.of_forall fun z => ?_
      simp only [p,undo he]
      change (b*z.1-a*z.2)*f z.1 = _
      ring
    _ = _ := by
      rw [integral_sub (h₁.const_mul _) (h₂.const_mul _),integral_const_mul,integral_const_mul,
        hx,hy,mul_zero,sub_zero]

theorem Payoff.identity (h : Payoff f) (ht : t ∈ Ico (0:ℝ) 1) :
    (∫ g, diffusion f t g ∂normal) = ∫ g, g * f g ∂normal := by
  let b := √(1-t)
  have hb : 0 < b := Real.sqrt_pos.mpr (sub_pos.mpr ht.2)
  let p := fun z : ℝ × ℝ => z.2*f ((turn (√t) b z).1)
  have hi : Integrable p (normal.prod normal) :=
    (Smoothing.first.comp_snd normal).mul_bdd
      (h.meas.comp (turn (√t) b).continuous.measurable.fst).aestronglyMeasurable
      (Eventually.of_forall fun _ => h.bound _)
  have he : (∫ z, p z ∂normal.prod normal) = b * ∫ g, g*f g ∂normal :=
    h.regression (axes ⟨ht.1,ht.2.le⟩)
  apply mul_left_cancel₀ hb.ne'
  rw [← he,integral_prod p hi,← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun g => ?_
  simp only [diffusion,normal_first h.meas (sub_pos.mpr ht.2),← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  change b*(y/b*f (√t*g+b*y)) = y*f (√t*g+b*y)
  field_simp

end RegularCapacity.Flow
end
