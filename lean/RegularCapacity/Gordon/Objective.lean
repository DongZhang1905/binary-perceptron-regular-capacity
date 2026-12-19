import RegularCapacity.Gordon.Covariance
import RegularCapacity.Gordon.Laws
import RegularCapacity.Spectral.Conditioning
import RegularCapacity.Gaussian.MatrixNorm

/-!
# The unit sphere and the two normalized score functions
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Gordon

open MeasureTheory Filter Topology Set
open ProbabilityTheory Spectral Matrix
open scoped RealInnerProductSpace Real
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

abbrev UnitVec (κ : Type*) [Fintype κ] := {v : κ → ℝ // energy v = 1}
abbrev Tests (r : ι → ℝ) (K : ℝ) := {w : ι → ℝ // Allowed r w K}

theorem unit_compact (κ : Type*) [Fintype κ] : CompactSpace (UnitVec κ) := by
  have he : {v : κ → ℝ | energy v = 1} =
      (fun z : EuclideanSpace ℝ κ => z.ofLp) '' Metric.sphere 0 1 := by
    ext v
    simp only [mem_ofPred_eq,mem_image,Metric.mem_sphere,dist_zero_right]
    constructor
    · intro hv
      refine ⟨WithLp.toLp 2 v,?_,rfl⟩
      have he : ‖WithLp.toLp 2 v‖^2 = 1 := (Gaussian.norm_sq _).trans hv
      nlinarith [norm_nonneg (WithLp.toLp 2 v)]
    rintro ⟨z,hz,rfl⟩
    rw [← Gaussian.norm_sq,hz,one_pow]
  refine (isCompact_iff_compactSpace (s := {v : κ → ℝ | energy v = 1})).mp ?_
  rw [he]
  exact (isCompact_sphere _ _).image (PiLp.continuous_ofLp _ _)

def shift (n t u : ℝ) (r : ι → ℝ) (x : κ → ℝ) (w : ι → ℝ) :=
  1 - t*avg n r*energy x - trialCost (tilt r t) w - u

def raw (n t u : ℝ) (r : ι → ℝ) (d : ι × κ → ℝ) (x : κ → ℝ) (w : ι → ℝ) :=
  2 / √n * (∑ i, ∑ j, (w i * x j) * d (i,j)) + shift n t u r x w

theorem continuous_raw (n t u : ℝ) (r : ι → ℝ) (x : κ → ℝ) (w : ι → ℝ) :
    Continuous (fun d => raw n t u r d x w) := by
  unfold raw
  exact (continuous_const.mul (continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply (i,j)))).add
      continuous_const

theorem left_le {n t u : ℝ} (r : ι → ℝ) (z : Space ι κ) (hz : scalar z ≤ 0)
    (x : κ → ℝ) (w : ι → ℝ) :
    ⟪(2 / √n) • left x w,z⟫ + shift n t u r x w ≤ raw n t u r (data z) x w := by
  rw [real_inner_smul_left,left_eval,raw]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (add_le_of_nonpos_left
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (size_nonneg _) (size_nonneg _)) hz))
    (by positivity)) _

variable [DecidableEq κ]

theorem as_primary {n : ℝ} (hn : 0 < n) (t u : ℝ) (B : κ → ℝ) (r : ι → ℝ)
    (A : Matrix ι κ ℝ) (v : κ → ℝ) (w : ι → ℝ) :
    raw n t u r (fun p => √n*A p.1 p.2) (rootMat B *ᵥ v) w =
      primary A n B (tilt r t) v w - u := by
  have he : avg n (tilt r t) = t*avg n r := by
    simp only [avg,tilt,← Finset.mul_sum,mul_div_assoc]
  have hs (x : κ → ℝ) : (∑ i, ∑ j, (w i*x j)*(√n*A i j)) =
      √n * (w ⬝ᵥ A *ᵥ x) := by
    simp only [mulVec,dotProduct,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp only [primary,raw,shift,he,hs]
  rw [← mul_assoc,div_mul_cancel₀ _ (Real.sqrt_pos.mpr hn).ne']
  ring

theorem as_auxiliary (n t u : ℝ) (B : κ → ℝ) (r : ι → ℝ)
    (z : Space ι κ) (v : κ → ℝ) (w : ι → ℝ) :
    ⟪(2 / √n) • right (rootMat B *ᵥ v) w,z⟫ + shift n t u r (rootMat B *ᵥ v) w =
      auxiliary n t B r (g n z) (h n z) v w - u := by
  simp only [real_inner_smul_left,right_eval,shift,size,auxiliary,g,h,smul_dotProduct,
    smul_eq_mul,dotProduct_comm (first z) w,dotProduct_comm (second z) (rootMat B *ᵥ v)]
  ring

end RegularCapacity.Gordon
end
