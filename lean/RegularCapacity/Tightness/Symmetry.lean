import RegularCapacity.Tightness.Unique

/-!
# Symmetrization preserves the affinity almost everywhere at a maximum
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Tightness

open MeasureTheory Filter Topology Set
open Columns Projection Remaining ProbabilityTheory RegularCapacity.Positive
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {B : NNReal → Ω → ℝ} {F : Information Ω} {Z D W : Lp ℝ 2 μ}
variable {a δ θ : ℝ} {P : Columns.Path}

theorem symm_comparison (Q : Columns.Path) (r : ℝ) :
    capacityAt Q.h r ≤ capacityAt Q.symm.h r :=
  integral_mono (Q.integrable_sq r 1) (Q.symm.integrable_sq r 1)
    (fun s => pow_le_pow_left₀ (Q.range s).1 (Q.increases s) 2)

omit [IsProbabilityMeasure μ] in
theorem Optimum.symm (h : Optimum F Z P D) : Optimum F Z P.symm D :=
  ⟨h.full.symm,h.terminal,h.admissible.1.trans (symm_comparison P 0),
    fun r hr => (h.admissible.2 r hr).trans (symm_comparison P r)⟩

theorem Optimum.invariant (h : Optimum F Z P D) (H : IsPreBrownianReal B μ)
    (hf : Reveals μ F B) (hZ : ⇑Z =ᵐ[μ] B 1) :
    P.symm.h =ᵐ[volume.restrict (Ioc (0:ℝ) 1)] P.h := by
  have he := (h.symm.total H hf hZ).symm.trans (h.total H hf hZ)
  have hi := (P.symm.integrable_sq 0 1).sub (P.integrable_sq 0 1)
  have hn : ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) 1), 0 ≤ P.symm.h s^2-P.h s^2 :=
    .of_forall fun s => sub_nonneg.2 (pow_le_pow_left₀ (P.range s).1 (P.increases s) 2)
  have hz : (∫ s in Ioc (0:ℝ) 1, P.symm.h s^2-P.h s^2) = 0 := by
    rw [integral_sub (P.symm.integrable_sq 0 1) (P.integrable_sq 0 1)]
    exact sub_eq_zero.2 he
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hn hi).1 hz] with s hs
  change P.symm.h s^2-P.h s^2 = 0 at hs
  nlinarith [(P.range s).1,(P.symm.range s).1]

theorem Optimum.fixed_rows (h : Optimum F Z P D) (H : IsPreBrownianReal B μ)
    (hf : Reveals μ F B) (hZ : ⇑Z =ᵐ[μ] B 1)
    (hW : ∀ᵐ ω ∂μ, 0 ≤ Z ω+W ω) (h₀ : ‖W‖ ≤ ‖D‖)
    (hr : ∀ r ∈ Icc (0:ℝ) 1, threshold F Z * ‖(F.past μ).residual r W‖^2 ≤
      capacityAt P.h r) : D = W := by
  have ha := (greatest H hf hZ).1.1
  exact h.unique ⟨h.full,hW,(mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg W) h₀ 2) ha.le).trans h.admissible.1,hr⟩ H hf hZ

end RegularCapacity.Tightness
end
