import RegularCapacity.HeatSpace.Average

/-!
# The Gaussian first moment as an explicit matrix Jacobian
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.HeatSpace

open MeasureTheory Filter Topology Set
open ProbabilityTheory Obstruction Matrix
open scoped RealInnerProductSpace Real
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {n L c : ℝ} {F : Matrix ι κ ℝ → κ → ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {D : Ω → Matrix ι κ ℝ}

def V (n : ℝ) (F : Matrix ι κ ℝ → κ → ℝ) (c : ℝ)
    (X : Matrix ι κ ℝ) : Matrix κ (ι × κ) ℝ :=
  Matrix.of fun j i => ∫ z, (z.ofLp i / c) * sample n F c X j z ∂stdGaussian (Space ι κ)

theorem action (hF : LipschitzOutput n L F) (c : ℝ) (X : Matrix ι κ ℝ)
    (h : ι × κ → ℝ) (j : κ) :
    (V n F c X *ᵥ h) j =
      ∫ z, ⟪c⁻¹ • WithLp.toLp 2 h,z⟫ * sample n F c X j z ∂stdGaussian (Space ι κ) := by
  have hi (i : ι × κ) (_ : i ∈ Finset.univ) :
      Integrable (fun z : Space ι κ => z i / c * sample n F c X j z * h i)
        (stdGaussian (Space ι κ)) :=
    ((((Gordon.coords (ι × κ)).law i).hasGaussianLaw.integrable.div_const c).mul_bdd
      (sample_cont hF c X j).aestronglyMeasurable
      (Eventually.of_forall (sample_bound n F c X j))).mul_const _
  simp only [Matrix.mulVec,dotProduct,V,of_apply,← integral_mul_const,← integral_finsetSum _ hi]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [real_inner_smul_left]
  simp only [PiLp.inner_apply,RCLike.inner_apply,
    conj_trivial,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

omit [Fintype ι] [Fintype κ] in
theorem shift (hc : 0 < c) (n : ℝ) (F : Matrix ι κ ℝ → κ → ℝ) (X : Matrix ι κ ℝ)
    (j : κ) (h : ι × κ → ℝ) (t : ℝ) (z : Space ι κ) :
    sample n F c (X + t • unflatten h) j z =
      sample n F c X j (z + t • (c⁻¹ • WithLp.toLp 2 h)) := by
  unfold sample
  have he : c • unflatten (z + t • (c⁻¹ • WithLp.toLp 2 h)).ofLp =
      c • unflatten z.ofLp + t • unflatten h := by
    ext i k
    change c * (z (i,k) + t * (c⁻¹ * h (i,k))) = c * z (i,k) + t * h (i,k)
    field_simp
  rw [he,add_assoc,add_comm (t • unflatten h)]

theorem jacobian (ha : Gaussian.Entries μ D n) (hF : LipschitzOutput n L F)
    (hc : 0 < c) (X : Matrix ι κ ℝ) :
    JacobianAt (average μ (fun ω => (c * √n) • D ω) n F) X (V n F c X) := by
  intro h j
  simp only [mean ha hF,shift hc,action hF]
  exact directional (sample_cont hF c X j) (sample_bound n F c X j) _

end RegularCapacity.HeatSpace
end
