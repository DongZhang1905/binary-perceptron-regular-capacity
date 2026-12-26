import RegularCapacity.Readout.Observable
import RegularCapacity.Projection.Nested

/-!
# Nonexpansive retractions onto closed convex sets in a real Hilbert space
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Extension

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Empirical Readout Obstruction
open scoped Real InnerProductSpace
variable {p q k : ℕ} {K L t : ℝ}

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem displacement {x y u v : H} (hu : ⟪x-u,v-u⟫_ℝ ≤ 0) (hv : ⟪y-v,u-v⟫_ℝ ≤ 0) :
    ‖u-v‖ ≤ ‖x-y‖ := by
  have he : ‖u-v‖^2 ≤ ⟪x-y,u-v⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_left]
    rw [← neg_sub u v,inner_neg_right,inner_sub_left] at hu
    rw [inner_sub_left] at hv
    linarith
  rcases (norm_nonneg (u-v)).eq_or_lt with hz|hz
  · rw [← hz];exact norm_nonneg _
  apply le_of_mul_le_mul_right _ hz
  rw [← sq]
  exact he.trans (real_inner_le_norm _ _)

theorem retract {S : Set H} (hn : S.Nonempty) (hc : IsClosed S) (hv : Convex ℝ S) :
    ∃ f : H → H, (∀ x, f x ∈ S) ∧ (∀ x ∈ S, f x = x) ∧
      ∀ x y, ‖f x-f y‖ ≤ ‖x-y‖ := by
  choose f hf he using fun x => exists_norm_eq_iInf_of_complete_convex hn hc.isComplete hv x
  have h (x : H) (y : H) (hy : y ∈ S) : ⟪x-f x,y-f x⟫_ℝ ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hv (hf x)).mp (he x) y hy
  refine ⟨f,hf,?_,fun x y => displacement (h x _ (hf y)) (h y _ (hf x))⟩
  intro x hx
  have ht := h x x hx
  rw [real_inner_self_eq_norm_sq] at ht
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm ht (sq_nonneg _))))).symm

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

theorem norm_eq (x : E p) : ‖x‖ = length x.ofLp := by
  rw [length,← Gaussian.norm_sq,Real.sqrt_sq (norm_nonneg _)]

end RegularCapacity.Extension
end

/-!
# Clipping vectors in Euclidean norm
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Extension

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Empirical Readout Obstruction
open scoped Real InnerProductSpace
variable {p q k : ℕ} {K L t : ℝ}

structure Ball (K : ℝ) (f : Vec p → Vec p) : Prop where
  range : ∀ x, length (f x) ≤ K
  fixed : ∀ x, length x ≤ K → f x = x
  lip : ∀ x y, gap (f x) (f y) ≤ gap x y

theorem ball (p : ℕ) (hK : 0 ≤ K) : ∃ f : Vec p → Vec p, Ball K f := by
  have hn : (Metric.closedBall (0 : E p) K).Nonempty := ⟨_,Metric.mem_closedBall_self hK⟩
  obtain ⟨f,hf,he,hl⟩ := retract hn Metric.isClosed_closedBall (convex_closedBall _ _)
  let g (x : Vec p) := (f (WithLp.toLp 2 x)).ofLp
  refine ⟨g,fun x => ?_,fun x hx => ?_,fun x y => ?_⟩
  · have h := hf (WithLp.toLp 2 x)
    rw [Metric.mem_closedBall,dist_zero_right,norm_eq] at h
    exact h
  · have hh : WithLp.toLp 2 x ∈ Metric.closedBall (0 : E p) K := by
      rw [Metric.mem_closedBall,dist_zero_right,norm_eq];exact hx
    exact congrArg WithLp.ofLp (he _ hh)
  have h := hl (WithLp.toLp 2 x) (WithLp.toLp 2 y)
  rw [norm_eq,norm_eq] at h
  exact h

def clipBall (p : ℕ) (K : ℝ) : Vec p → Vec p :=
  (ball p (le_max_right K 0)).choose

theorem ball_spec (p : ℕ) (hK : 0 ≤ K) : Ball K (clipBall p K) := by
  have h : Ball (max K 0) (clipBall p K) := (ball p (le_max_right K 0)).choose_spec
  rwa [max_eq_left hK] at h

end RegularCapacity.Extension
end

/-!
# Frobenius projection onto a bounded operator ball
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Extension

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Empirical Readout Obstruction
open scoped Real InnerProductSpace
variable {p q k : ℕ} {K L t : ℝ}

abbrev HMat (p q : ℕ) := EuclideanSpace ℝ (Fin q × Fin p)

def unpack (x : HMat p q) : Matrix (Fin p) (Fin q) ℝ := Matrix.of (fun i j => x (j,i))
def pack (A : Matrix (Fin p) (Fin q) ℝ) : HMat p q := WithLp.toLp 2 (flat A)

theorem operator_norm (x : HMat p q) : ‖x‖ = normF (unpack x) := by
  rw [normF,← energy_flat]
  change ‖x‖ = √(energy x.ofLp)
  rw [← Gaussian.norm_sq,Real.sqrt_sq (norm_nonneg _)]

theorem operator_closed (p q : ℕ) (K : ℝ) :
    IsClosed {x : HMat p q | Bound (unpack x) K} := by
  simp only [Bound,ofPred_forall]
  apply isClosed_iInter
  intro y
  apply isClosed_le _ continuous_const
  unfold energy Matrix.mulVec unpack dotProduct
  simp only [Matrix.of_apply]
  fun_prop

theorem operator_convex (p q : ℕ) (K : ℝ) :
    Convex ℝ {x : HMat p q | Bound (unpack x) K} := by
  intro x hx y hy r s hr hs hrs v
  have he : unpack (r • x+s • y) *ᵥ v = r • (unpack x *ᵥ v) + s • (unpack y *ᵥ v) := by
    change (r • unpack x + s • unpack y) *ᵥ v = _
    rw [add_mulVec,smul_mulVec,smul_mulVec]
  rw [he]
  calc
    _ ≤ r * energy (unpack x *ᵥ v) + s * energy (unpack y *ᵥ v) := by
      simp only [energy,Finset.mul_sum,← Finset.sum_add_distrib,Pi.add_apply,Pi.smul_apply,
        smul_eq_mul]
      apply Finset.sum_le_sum
      intro j _
      generalize (unpack x *ᵥ v) j = a
      generalize (unpack y *ᵥ v) j = b
      nlinarith only [mul_nonneg (mul_nonneg hr hs) (sq_nonneg (a-b)),
        congrArg (· * (r*a^2+s*b^2)) hrs]
    _ ≤ r * (K*energy v) + s * (K*energy v) := add_le_add
      (mul_le_mul_of_nonneg_left (hx v) hr) (mul_le_mul_of_nonneg_left (hy v) hs)
    _ = _ := by rw [← add_mul,hrs,one_mul]

end RegularCapacity.Extension
end

/-!
# A globally nonexpansive truncation of the design
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Extension

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Empirical Readout Obstruction
open scoped Real InnerProductSpace
variable {p q k : ℕ} {K L t : ℝ}

abbrev Mat (p q : ℕ) := Matrix (Fin p) (Fin q) ℝ

structure Cap (K : ℝ) (f : Mat p q → Mat p q) : Prop where
  range : ∀ A, Bound (f A) K
  fixed : ∀ A, Bound A K → f A = A
  lip : ∀ A B, normF (f A - f B) ≤ normF (A-B)

theorem cap (p q : ℕ) (hK : 0 ≤ K) : ∃ f : Mat p q → Mat p q, Cap K f := by
  have hn : {x : HMat p q | Bound (unpack x) K}.Nonempty := by
    refine ⟨0,fun y => ?_⟩
    change energy ((0 : Mat p q) *ᵥ y) ≤ _
    rw [zero_mulVec]
    simpa [energy] using mul_nonneg hK (energy_nonneg y)
  obtain ⟨f,hf,he,hl⟩ := retract hn (operator_closed p q K) (operator_convex p q K)
  refine ⟨fun A => unpack (f (pack A)),fun A => hf (pack A),fun A h => ?_,fun A B => ?_⟩
  · have ha : pack A ∈ {x : HMat p q | Bound (unpack x) K} := h
    rw [he (pack A) ha];rfl
  have ht := hl (pack A) (pack B)
  rw [operator_norm,operator_norm] at ht
  exact ht

def clipOp (K : ℝ) : Mat p q → Mat p q := (cap p q (le_max_right K 0)).choose

theorem cap_spec (p q : ℕ) (hK : 0 ≤ K) : Cap K (clipOp (p := p) (q := q) K) := by
  have h : Cap (max K 0) (clipOp (p := p) (q := q) K) := (cap p q (le_max_right K 0)).choose_spec
  rwa [max_eq_left hK] at h

end RegularCapacity.Extension
end
