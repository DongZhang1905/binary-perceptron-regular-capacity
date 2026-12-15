import RegularCapacity.Bridge.Orthogonal
import RegularCapacity.Tightness.Symmetry

/-!
# Rigidity of every optimal correction on uniformly slack intervals
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Bridge

open MeasureTheory Filter Topology Set
open Columns Projection Remaining ProbabilityTheory RegularCapacity.Positive
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {B : NNReal → Ω → ℝ} {F : Information Ω} {Z D W : Lp ℝ 2 μ}
variable {a δ θ : ℝ} {P : Columns.Path}
open Tightness

/-- A uniform margin on a set of times is enough. No regularity of
the cost density and no stochastic integral representation is used. -/
def SlackOn (F : Information Ω) (Z : Lp ℝ 2 μ) (P : Columns.Path)
    (D : Lp ℝ 2 μ) (S : Set ℝ) : Prop :=
  ∃ ε > 0, ∀ r ∈ S, threshold F Z * ‖(F.past μ).residual r D‖^2 + ε ≤ capacityAt P.h r

theorem mix_tail {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : Past E) (x y : E) (r : ℝ) {a θ : ℝ}
    (ha : 0 < a) (hθ : 0 < θ) (hu : 4*θ ≤ 1) :
    a*‖F.residual r (blend θ x y)‖^2 ≤
      a*‖F.residual r x‖^2 + 4*θ*(a*‖y‖^2) := by
  rw [residual_blend]
  apply (mul_le_mul_of_nonneg_left (square_convex hθ.le hu _ _) ha.le).trans
  have hh : ‖F.residual r y‖^2 ≤ ‖y‖^2 := by
    linarith only [energy_decomp F r y,sq_nonneg ‖F.predict r y‖]
  linarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ θ*a),
    mul_nonneg (mul_nonneg ha.le hθ.le) (sq_nonneg ‖F.residual r x‖)]

variable {S : Set ℝ}

theorem rigidity (H : IsPreBrownianReal B μ) (hf : Reveals μ F B) (hz : ⇑Z =ᵐ[μ] B 1)
    (h : Optimum F Z P D) (hs : SlackOn F Z P D S)
    (hw : ∀ᵐ ω ∂μ, 0 ≤ Z ω+W ω) (hn : ‖W‖ ≤ ‖D‖)
    (ht : ∀ r ∈ Icc (0:ℝ) 1, r ∉ S →
      ‖(F.past μ).residual r W‖ ≤ ‖(F.past μ).residual r D‖) : D = W := by
  obtain ⟨ε,he,hε⟩ := hs
  let a := threshold F Z
  have ha : 0 < a := (greatest H hf hz).1.1
  let θ := min (1/4) (ε/(4*(a*‖W‖^2+1)))
  have hp : 0 < θ := by dsimp [θ]; positivity
  have hu : 4*θ ≤ 1 := by linarith [show θ ≤ 1/4 from min_le_left _ _]
  have hm : 4*θ*(a*‖W‖^2) ≤ ε := by
    have he' := (le_div_iff₀ (by positivity : 0 < 4*(a*‖W‖^2+1))).1
      (show θ ≤ ε/(4*(a*‖W‖^2+1)) from min_le_right _ _)
    linarith only [he',hp]
  have hy : D = blend θ D W := by
    apply h.fixed_rows H hf hz (preserves hp.le hu h.terminal hw)
    · apply (blend_norm hp.le hu D W).trans
      linarith only [mul_le_mul_of_nonneg_left hn hp.le]
    intro r hr
    by_cases h' : r ∈ S
    · exact (mix_tail (F.past μ) D W r ha hp hu).trans
        ((add_le_add le_rfl hm).trans (hε r h'))
    rw [residual_blend]
    exact norm_mix ha.le (sub_nonneg.2 hu) (by positivity) (by ring) (h.admissible.2 r hr)
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (ht r hr h') 2) ha.le).trans
        (h.admissible.2 r hr))
  have heq : (4*θ) • (D-W) = 0 := by
    rw [blend,sub_smul,one_smul] at hy
    rw [smul_sub]
    linear_combination (norm := abel) hy
  exact sub_eq_zero.mp ((smul_eq_zero.mp heq).resolve_left (by positivity))

end RegularCapacity.Bridge
end
