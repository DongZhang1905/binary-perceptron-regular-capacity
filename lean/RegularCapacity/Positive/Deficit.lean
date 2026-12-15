import RegularCapacity.Positive.Corrections
import RegularCapacity.Remaining.Bound

/-!
# The last interval

The covered grid value leaves only the last Brownian increment to
bound the mean deficit. Symmetry and normalization of the reference
variable follow from the same process law.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Positive

open MeasureTheory Set Filter Topology
open Columns Projection Remaining
open ProbabilityTheory Endpoint

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {B : NNReal → Ω → ℝ} {Z : Lp ℝ 2 μ}
variable (H : IsPreBrownianReal B μ) (hZ : ⇑Z =ᵐ[μ] B 1)

omit [IsProbabilityMeasure μ] in
theorem gauss_square {X : Ω → ℝ} {v : NNReal}
    (hx : HasLaw X (gaussianReal 0 v) μ) :
    (∫ ω, X ω^2 ∂μ) = (v:ℝ) :=
  (hx.integral_comp (f := fun x => x^2) (by fun_prop)).trans (second_moment v)

include H hZ in
omit [IsProbabilityMeasure μ] in
theorem standard : Standard Z := by
  have hx := (H.hasLaw_eval 1).congr hZ
  have hy : HasLaw (fun ω => -Z ω) (gaussianReal 0 1) μ := by
    apply (H.neg.hasLaw_eval 1).congr
    filter_upwards [hZ] with ω hw
    exact congrArg Neg.neg hw
  refine ⟨hx.identDistrib hy,?_⟩
  rw [norm_sq,gauss_square hx,NNReal.coe_one]

include hZ in
theorem last_error (δ : ℝ) (n : ℕ) :
    deficit (Z+partialSum H δ n) ≤ √(width n) := by
  let f := B 1-B (clock n)
  have hl : HasLaw f (gaussianReal 0 (nndist ((1:NNReal) : ℝ) (clock n : ℝ))) μ :=
    H.hasLaw_sub _ _
  have hf : MemLp f 2 μ := hl.hasGaussianLaw.memLp (by norm_num)
  have he := mean_abs_le hf
  rw [gauss_square hl,last_size] at he
  refine le_trans ?_ he
  apply integral_mono_ae (negative_integrable
    ((Lp.memLp (Z+partialSum H δ n)).integrable (by norm_num)))
      (hf.integrable (by norm_num)).abs
  filter_upwards [hZ,covers H δ n,Lp.coeFn_add Z (partialSum H δ n)] with ω hz hc ha
  rw [negative,ha,Pi.add_apply,hz]
  apply max_le (abs_nonneg _)
  apply le_trans _ (neg_le_abs _)
  dsimp only [f,Pi.sub_apply]
  linarith

def endpoint (H : IsPreBrownianReal B μ) : Lp ℝ 2 μ :=
  ((H.hasLaw_eval 1).hasGaussianLaw.memLp (p := 2) (by norm_num)).toLp _

omit [IsProbabilityMeasure μ] in
theorem endpoint_ae (H : IsPreBrownianReal B μ) : ⇑(endpoint H) =ᵐ[μ] B 1 :=
  MemLp.coeFn_toLp _
end RegularCapacity.Positive
end
