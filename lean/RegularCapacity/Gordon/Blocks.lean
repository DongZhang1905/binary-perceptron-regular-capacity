import RegularCapacity.Gordon.Comparison
import RegularCapacity.Spectral.Trial

/-!
# A common Gaussian space for the two matrix problems
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Gordon

open MeasureTheory Filter Topology Set
open ProbabilityTheory Spectral Matrix
open scoped RealInnerProductSpace Real
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

abbrev Index (ι κ : Type*) := Option (ι × κ) ⊕ (ι ⊕ κ)
abbrev Space (ι κ : Type*) [Fintype ι] [Fintype κ] := EuclideanSpace ℝ (Index ι κ)

def scalar (z : Space ι κ) := z (.inl none)
def data (z : Space ι κ) (p : ι × κ) := z (.inl (some p))
def first (z : Space ι κ) (i : ι) := z (.inr (.inl i))
def second (z : Space ι κ) (j : κ) := z (.inr (.inr j))

def size (x : ι → ℝ) := √(energy x)

theorem size_nonneg (x : ι → ℝ) : 0 ≤ size x := Real.sqrt_nonneg _

theorem size_dot (x y : ι → ℝ) : x ⬝ᵥ y ≤ size x * size y := by
  rw [size,size,← Real.sqrt_mul (energy_nonneg _)]
  exact Real.le_sqrt_of_sq_le (sq_dot_le x y)

theorem size_self (x : ι → ℝ) : size x * size x = x ⬝ᵥ x :=
  (Real.mul_self_sqrt (energy_nonneg x)).trans (energy_dot x)

def left (x : κ → ℝ) (w : ι → ℝ) : Space ι κ :=
  WithLp.toLp 2 (Sum.elim (fun p => p.elim (size w * size x) (fun q => w q.1 * x q.2))
    (fun _ => 0))

def right (x : κ → ℝ) (w : ι → ℝ) : Space ι κ :=
  WithLp.toLp 2 (Sum.elim (fun _ => 0) (Sum.elim (fun i => size x*w i) (fun j => size w*x j)))

theorem block_inner (z v : Space ι κ) :
    ⟪z,v⟫ = scalar z * scalar v + (∑ i, ∑ j, data z (i,j)*data v (i,j)) +
      (first z ⬝ᵥ first v + second z ⬝ᵥ second v) := by
  rw [real_inner_comm,EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct,
    Fintype.sum_sum_type,Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_sum_type]
  rfl

theorem left_eval (x : κ → ℝ) (w : ι → ℝ) (z : Space ι κ) :
    ⟪left x w,z⟫ = size w * size x * scalar z +
      ∑ i, ∑ j, (w i*x j) * data z (i,j) := by
  simp only [block_inner,left,scalar,first,second,data,dotProduct,
    Sum.elim_inl,Sum.elim_inr,Option.elim_none,Option.elim_some,zero_mul,Finset.sum_const_zero,
    add_zero]

theorem right_eval (x : κ → ℝ) (w : ι → ℝ) (z : Space ι κ) :
    ⟪right x w,z⟫ = size x * (w ⬝ᵥ first z) + size w * (x ⬝ᵥ second z) := by
  simp only [block_inner,right,scalar,first,second,data,dotProduct,
    Sum.elim_inl,Sum.elim_inr,zero_mul,Finset.sum_const_zero,zero_add,Finset.mul_sum,mul_assoc]

theorem orthogonal (x y : κ → ℝ) (w v : ι → ℝ) : ⟪left x w,right y v⟫ = 0 := by
  simp only [left_eval,scalar,data,right,Sum.elim_inl,mul_zero,
    Finset.sum_const_zero,add_zero]

theorem left_inner (x y : κ → ℝ) (w v : ι → ℝ) :
    ⟪left x w,left y v⟫ = size w * size x * (size v * size y) + (w ⬝ᵥ v) * (x ⬝ᵥ y) := by
  rw [left_eval,dotProduct,dotProduct,Finset.sum_mul]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_mul_mul_comm _ _ _ _

theorem right_inner (x y : κ → ℝ) (w v : ι → ℝ) :
    ⟪right x w,right y v⟫ = size x * (size y * (w ⬝ᵥ v)) + size w * (size v * (x ⬝ᵥ y)) := by
  rw [right_eval,show first (right y v) = size y • v from rfl,
    show second (right y v) = size v • y from rfl,dotProduct_smul,dotProduct_smul]
  rfl

end RegularCapacity.Gordon
end
