import RegularCapacity.Spectral.JointRisk
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Realizing the Hilbert frame on a time interval

Take μ to be Lebesgue measure restricted to the interval. All formulas
hold for any finite measure, including the zero measure. The operator
V at each time is a matrix with one column for each noise coordinate.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Spectral

open Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable [DecidableEq ι] [DecidableEq κ]

open MeasureTheory
open scoped InnerProductSpace ENNReal

variable {T : Type*} [MeasurableSpace T] {μ : Measure T} [IsFiniteMeasure μ]
variable {V : T → Matrix κ (ι × κ) ℝ} {n : ℝ}

abbrev NoiseSpace (ι κ : Type*) := EuclideanSpace ℝ (ι × κ)

def rowVector (V : T → Matrix κ (ι × κ) ℝ) (j : κ) (t : T) : NoiseSpace ι κ :=
  WithLp.toLp 2 (V t j)

def SquareIntegrable (μ : Measure T) (V : T → Matrix κ (ι × κ) ℝ) :=
  ∀ j, MemLp (rowVector V j) 2 μ

def lifted (h : SquareIntegrable μ V) (j : κ) : Lp (NoiseSpace ι κ) 2 μ :=
  (h j).toLp _

def direction (n : ℝ) (i : ι) (j : κ) : NoiseSpace ι κ :=
  EuclideanSpace.single (i,j) (√n)⁻¹

def intervalFrame (μ : Measure T) [IsFiniteMeasure μ] (n : ℝ) (i : ι) (j : κ) :
    Lp (NoiseSpace ι κ) 2 μ := Lp.const 2 μ (direction n i j)

omit [DecidableEq ι] [DecidableEq κ] in
theorem inner_noise (x y : NoiseSpace ι κ) : ⟪x,y⟫_ℝ = x.ofLp ⬝ᵥ y.ofLp := by
  simp [PiLp.inner_apply,dotProduct,mul_comm]

theorem inner_direction (x : NoiseSpace ι κ) (n : ℝ) (i : ι) (j : κ) :
    ⟪x,direction n i j⟫_ℝ = (√n)⁻¹*x (i,j) := by
  simp [direction,EuclideanSpace.inner_single_right]

omit [Fintype ι] [Fintype κ] in
theorem direction_apply (n : ℝ) (i a : ι) (j b : κ) :
    direction n i j (a,b) = if i = a then (if j = b then (√n)⁻¹ else 0) else 0 := by
  simp [direction,PiLp.single_apply]
  split_ifs <;> grind

theorem interval_frame (μ : Measure T) [IsFiniteMeasure μ] (hn : 0 < n) :
    Frame (intervalFrame (ι := ι) (κ := κ) μ n) (μ.real Set.univ/n) := by
  intro i j a b
  have hi : ⟪intervalFrame μ n i j,intervalFrame μ n a b⟫_ℝ =
      ∫ _ : T, ⟪direction n i j,direction n a b⟫_ℝ ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_const 2 μ (direction n i j),Lp.coeFn_const 2 μ (direction n a b)]
      with t hi hj
    exact congrArg₂ (inner ℝ) hi hj
  rw [hi,integral_const,smul_eq_mul,inner_direction,direction_apply]
  have he : (√n)⁻¹ * (√n)⁻¹ = n⁻¹ := by rw [← sq,inv_pow,Real.sq_sqrt hn.le]
  split_ifs <;> simp [he,div_eq_mul_inv]


def integratedGram (μ : Measure T) (V : T → Matrix κ (ι × κ) ℝ) : Matrix κ κ ℝ :=
  Matrix.of fun j k => ∫ t, ((V t)*(V t)ᵀ) j k ∂μ

def integratedDrift (μ : Measure T) (n : ℝ) (V : T → Matrix κ (ι × κ) ℝ) (i : ι) :=
  ∫ t, (√n)⁻¹ * ∑ j, V t j (i,j) ∂μ

omit [DecidableEq ι] [DecidableEq κ] [IsFiniteMeasure μ] in
theorem gram_eq (hv : SquareIntegrable μ V) (j k : κ) :
    integratedGram μ V j k = ⟪lifted hv j,lifted hv k⟫_ℝ := by
  rw [L2.inner_def,integratedGram,Matrix.of_apply]
  apply integral_congr_ae
  filter_upwards [(hv j).coeFn_toLp,(hv k).coeFn_toLp] with t h₁ h₂
  rw [lifted,lifted,h₁,h₂,inner_noise]
  rfl


theorem lp_const_pair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : T → E} (h : MemLp f 2 μ) (y : E) :
    Integrable (fun t => ⟪f t,y⟫_ℝ) μ ∧
    ⟪h.toLp f,Lp.const 2 μ y⟫_ℝ = ∫ t, ⟪f t,y⟫_ℝ ∂μ := by
  have he : (fun t => ⟪h.toLp f t,(Lp.const 2 μ y) t⟫_ℝ) =ᵐ[μ] (fun t => ⟪f t,y⟫_ℝ) := by
    filter_upwards [h.coeFn_toLp,Lp.coeFn_const 2 μ y] with t ht hu
    exact congrArg₂ (inner ℝ) ht hu
  rw [L2.inner_def]
  exact ⟨(L2.integrable_inner (𝕜 := ℝ) (h.toLp f) (Lp.const 2 μ y)).congr he,
    integral_congr_ae he⟩

theorem drift_eq (hv : SquareIntegrable μ V) (n : ℝ) :
    drift (intervalFrame μ n) (lifted hv) = integratedDrift μ n V := by
  funext i
  have he := fun j => lp_const_pair (hv j) (direction n i j)
  let f := fun j t => ⟪rowVector V j t,direction n i j⟫_ℝ
  calc
    _ = ∑ j, ∫ t, f j t ∂μ := Finset.sum_congr rfl fun j _ => (he j).2
    _ = ∫ t, ∑ j, f j t ∂μ :=
      (integral_finsetSum (f := f) _ fun j _ => (he j).1).symm
    _ = _ := by simp only [f,inner_direction,rowVector,integratedDrift,
        Finset.mul_sum]


omit [DecidableEq ι] [DecidableEq κ] [IsFiniteMeasure μ] in
theorem gram_diag (hv : SquareIntegrable μ V) (j : κ) :
    integratedGram μ V j j = ‖lifted hv j‖^2 := by
  rw [gram_eq hv,real_inner_self_eq_norm_sq]

omit [DecidableEq ι] [DecidableEq κ] [IsFiniteMeasure μ] in
theorem gram_trace (hv : SquareIntegrable μ V) (n : ℝ) :
    (integratedGram μ V).trace/n = avg n (diagEnergy (lifted hv)) := by
  simp only [Matrix.trace,diag_apply,gram_diag hv,avg,diagEnergy]

omit [DecidableEq ι] [DecidableEq κ] [IsFiniteMeasure μ] in
theorem gram_form (hv : SquareIntegrable μ V) (y : κ → ℝ) :
    y ⬝ᵥ integratedGram μ V *ᵥ y = ‖∑ j, y j • lifted hv j‖^2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [dotProduct,Matrix.mulVec,gram_eq hv,sum_inner,inner_sum,
    real_inner_smul_left,real_inner_smul_right,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by rw [real_inner_comm]; ring

omit [DecidableEq ι] [DecidableEq κ] [IsFiniteMeasure μ] in
theorem gram_bound (hv : SquareIntegrable μ V) {ρ : ℝ} (hp : 0 ≤ ρ)
    (hg : Bound (integratedGram μ V) (ρ^2)) : GramBound (lifted hv) ρ := by
  intro y
  have hu := hg.quadratic y
  rw [gram_form hv,abs_of_nonneg (sq_nonneg _),Real.sqrt_sq hp] at hu
  exact hu

end RegularCapacity.Spectral
end
