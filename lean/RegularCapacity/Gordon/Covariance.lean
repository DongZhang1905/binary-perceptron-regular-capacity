import RegularCapacity.Gordon.Blocks

/-!
# The Gordon covariance identity and the scalar reflection
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Gordon

open MeasureTheory Filter Topology Set
open ProbabilityTheory Spectral Matrix
open scoped RealInnerProductSpace Real
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem difference (x y : κ → ℝ) (w v : ι → ℝ) :
    ⟪left x w,left y v⟫ - ⟪right x w,right y v⟫ =
      (size w*size v - w ⬝ᵥ v) * (size x*size y - x ⬝ᵥ y) := by
  rw [left_inner,right_inner]
  ring

theorem ordered {V W : Type*} (x : V → κ → ℝ) (w : W → ι → ℝ) (c : ℝ) :
    Ordered (fun i j => c • left (x i) (w j)) (fun i j => c • right (x i) (w j)) := by
  constructor
  · intro i j k l
    rw [real_inner_smul_left,real_inner_smul_right,orthogonal,mul_zero,mul_zero]
  · intro i j k l
    simp only [real_inner_smul_left,real_inner_smul_right,← mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (mul_self_nonneg c)
    rw [← sub_nonneg,difference]
    exact mul_nonneg (sub_nonneg.mpr (size_dot _ _)) (sub_nonneg.mpr (size_dot _ _))
  intro i j l
  simp only [real_inner_smul_left,real_inner_smul_right]
  have he := difference (x i) (x i) (w j) (w l)
  rw [size_self,sub_self,mul_zero] at he
  rw [sub_eq_zero.mp he]

variable [DecidableEq ι] [DecidableEq κ]

def axis (ι κ : Type*) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] :
    Space ι κ := EuclideanSpace.single (.inl none) 1

theorem axis_inner (z : Space ι κ) : ⟪axis ι κ,z⟫ = scalar z := by
  rw [axis,EuclideanSpace.inner_single_left,map_one,one_mul]
  rfl

theorem data_flip (z : Space ι κ) : data (flip (axis ι κ) z) = data z := by
  funext p
  let e : Space ι κ := EuclideanSpace.single (.inl (some p)) 1
  have he (y : Space ι κ) : ⟪e,y⟫ = data y p := by
    dsimp only [e]
    rw [EuclideanSpace.inner_single_left,map_one,one_mul]
    rfl
  have h₀ : ⟪e,axis ι κ⟫ = 0 := by
    rw [he]
    simp [data,axis,EuclideanSpace.single]
  rw [← he,flip_eval,h₀,mul_zero,sub_zero,he]

end RegularCapacity.Gordon
end
