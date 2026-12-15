import RegularCapacity.Endpoint.BlockLimit

/-!
# One terminal Gram bound controls all time blocks

Restriction of the time measure gives the order of quadratic forms.
Cauchy–Schwarz transfers this order to the operator bound, without a
commutativity assumption on the two Gram matrices.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Endpoint

open Spectral

open Matrix MeasureTheory
open scoped InnerProductSpace

variable {ι κ S : Type*} [Fintype ι] [Fintype κ]
variable [MeasurableSpace S] {μ ν : Measure S}
variable {V : S → Matrix κ (ι × κ) ℝ}

theorem gram_integral (hv : SquareIntegrable μ V) (x : κ → ℝ) :
    let f := fun t => ‖∑ j, x j • rowVector V j t‖^2
    Integrable f μ ∧ x ⬝ᵥ integratedGram μ V *ᵥ x = ∫ t, f t ∂μ := by
  intro f
  have h := lp_sum_ae (lifted hv) (rowVector V) x (fun j => (hv j).coeFn_toLp)
  rw [gram_form hv]
  exact ⟨sq_integrable _ _ h,lp_square_integral _ _ h⟩

theorem gram_mono (h : μ ≤ ν) (hv : SquareIntegrable ν V) (x : κ → ℝ) :
    x ⬝ᵥ integratedGram μ V *ᵥ x ≤ x ⬝ᵥ integratedGram ν V *ᵥ x := by
  have hu : SquareIntegrable μ V := fun j => (hv j).mono_measure h
  rw [(gram_integral hu x).2,(gram_integral hv x).2]
  exact integral_mono_measure h (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (gram_integral hv x).1

theorem gram_pair (hv : SquareIntegrable μ V) (x y : κ → ℝ) :
    y ⬝ᵥ integratedGram μ V *ᵥ x = ⟪∑ j, y j • lifted hv j,∑ j, x j • lifted hv j⟫_ℝ := by
  simp only [dotProduct,Matrix.mulVec,gram_eq hv,sum_inner,inner_sum,
    real_inner_smul_left,real_inner_smul_right,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem gram_restrict {ρ : ℝ} (h : μ ≤ ν) (hv : SquareIntegrable ν V)
    (hr : 0 ≤ ρ) (hg : Bound (integratedGram ν V) (ρ^2)) :
    Bound (integratedGram μ V) (ρ^2) := by
  have hu : SquareIntegrable μ V := fun j => (hv j).mono_measure h
  let F := fun x : κ → ℝ => ∑ j, x j • lifted hu j
  have hf (x) : ‖F x‖^2 ≤ ρ*energy x := by
    have hh := hg.quadratic x
    rw [Real.sqrt_sq hr] at hh
    rw [← gram_form hu]
    exact (gram_mono h hv x).trans ((le_abs_self _).trans hh)
  intro x
  let y := integratedGram μ V *ᵥ x
  have he : energy y = ⟪F y,F x⟫_ℝ := (energy_dot y).trans (gram_pair hu x y)
  have hh := real_inner_mul_inner_self_le (F y) (F x)
  rw [← he,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at hh
  rcases (energy_nonneg y).eq_or_lt with hz|hp
  · exact hz.ge.trans (mul_nonneg (sq_nonneg _) (energy_nonneg _))
  apply (mul_le_mul_iff_right₀ hp).mp
  apply (hh.trans (mul_le_mul (hf y) (hf x) (sq_nonneg _)
    (mul_nonneg hr (energy_nonneg _)))).trans
  exact le_of_eq (by unfold y; ring)

end RegularCapacity.Endpoint
end
