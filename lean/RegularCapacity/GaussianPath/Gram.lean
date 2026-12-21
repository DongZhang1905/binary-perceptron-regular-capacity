import RegularCapacity.GaussianPath.Process
import RegularCapacity.Endpoint.Restriction

/-!
# From directional control to the integrated matrix on all time restrictions
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open ProbabilityTheory Obstruction Matrix Spectral Endpoint
open scoped Real RealInnerProductSpace
universe u
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {D : ℝ → Matrix κ (ι × κ) ℝ} {L : ℝ}

theorem row_sum (D : ℝ → Matrix κ (ι × κ) ℝ) (x : κ → ℝ) (s : ℝ) :
    ‖∑ j, x j • rowVector D j s‖ ^ 2 = energy ((D s)ᵀ *ᵥ x) := by
  have he : (∑ j, x j • rowVector D j s).ofLp = (D s)ᵀ *ᵥ x := by
    funext i
    simp [rowVector,Matrix.mulVec,dotProduct,mul_comm]
  rw [← real_inner_self_eq_norm_sq,inner_noise,he,energy_dot]

theorem square_integrable (h : Controlled D L)
    (hm : ∀ j i, Measurable (fun s => D s j i)) :
    SquareIntegrable (volume.restrict (Ioo (0:ℝ) 1)) D := by
  classical
  intro j
  have hr : Measurable (rowVector D j) :=
    (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval (hm j))
  refine (memLp_two_iff_integrable_sq_norm hr.aestronglyMeasurable).mpr ?_
  have he := action_integrable h (Pi.single j 1)
  exact he.congr (Eventually.of_forall fun s => by
    simpa [Pi.single_apply] using (row_sum D (Pi.single j 1) s).symm)

theorem matrix_control (h : Controlled D L)
    (hv : SquareIntegrable (volume.restrict (Ioo (0:ℝ) 1)) D) :
    Bound (integratedGram (volume.restrict (Ioo (0:ℝ) 1)) D) ((L^2)^2) := by
  let F := fun x : κ → ℝ => ∑ j, x j • lifted hv j
  have hf (x) : ‖F x‖^2 ≤ L^2 * energy x := by
    rw [← gram_form hv,(gram_integral hv x).2]
    simp only [row_sum]
    exact action_le h x
  intro x
  let y := integratedGram (volume.restrict (Ioo (0:ℝ) 1)) D *ᵥ x
  have he : energy y = ⟪F y,F x⟫ := (energy_dot y).trans (gram_pair hv x y)
  have hh := real_inner_mul_inner_self_le (F y) (F x)
  rw [← he,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at hh
  rcases (energy_nonneg y).eq_or_lt with hz|hp
  · exact hz.ge.trans (mul_nonneg (sq_nonneg _) (energy_nonneg _))
  apply (mul_le_mul_iff_right₀ hp).mp
  apply (hh.trans (mul_le_mul (hf y) (hf x) (sq_nonneg _)
    (mul_nonneg (sq_nonneg _) (energy_nonneg _)))).trans
  exact le_of_eq (by ring)

end RegularCapacity.GaussianPath
end
