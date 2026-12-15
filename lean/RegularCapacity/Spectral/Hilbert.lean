import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Completing a matrix square with Hilbert-valued entries

Time and noise indices are kept in the common inner product space E.
For the path application E is the space of square-integrable noise
coefficients over an interval. All matrix actions below are on the
finite row or column index only.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Spectral

open Matrix
open scoped InnerProductSpace

variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A real matrix acts on a finite family of vectors. -/
def act (A : Matrix ι κ ℝ) (v : κ → E) (i : ι) := ∑ j, A i j • v j

def pair (v w : ι → E) := ∑ i, ⟪v i,w i⟫_ℝ

omit [Fintype ι] in
theorem act_mul (A : Matrix ι κ ℝ) (B : Matrix κ ν ℝ) (v : ν → E) :
    act (A * B) v = act A (act B v) := by
  funext i
  simp only [act,Matrix.mul_apply,Finset.sum_smul,Finset.smul_sum,smul_smul]
  exact Finset.sum_comm

theorem act_diag [DecidableEq ι] (d : ι → ℝ) (v : ι → E) :
    act (diagonal d) v = fun i => d i • v i := by
  funext i
  simp [act,diagonal_apply,ite_smul]

theorem act_one [DecidableEq ι] (v : ι → E) :
    act (1 : Matrix ι ι ℝ) v = v := by
  funext i
  simp [act,Matrix.one_apply,ite_smul]

theorem act_trans (A : Matrix ι κ ℝ) (v : κ → E) (w : ι → E) :
    pair (act A v) w = pair v (act Aᵀ w) := by
  simp only [act,pair,sum_inner,inner_sum,real_inner_smul_left,
    real_inner_smul_right,transpose_apply]
  exact Finset.sum_comm

omit [Fintype ι] in
theorem act_add (A B : Matrix ι κ ℝ) (v : κ → E) :
    act (A+B) v = act A v + act B v := by
  funext i
  simp [act,add_smul,Finset.sum_add_distrib]

omit [Fintype ι] in
theorem act_add_vec (A : Matrix ι κ ℝ) (v w : κ → E) :
    act A (v+w) = act A v + act A w := by
  funext i
  simp [act,smul_add,Finset.sum_add_distrib]

omit [Fintype ι] in
theorem act_sub_vec (A : Matrix ι κ ℝ) (v w : κ → E) :
    act A (v-w) = act A v - act A w := by
  funext i
  simp [act,smul_sub,Finset.sum_sub_distrib]

theorem pair_comm (v w : ι → E) : pair v w = pair w v :=
  Finset.sum_congr rfl fun _ _ => real_inner_comm _ _

theorem pair_sub_left (u v w : ι → E) : pair (u-v) w = pair u w - pair v w := by
  simp only [pair,Pi.sub_apply,inner_sub_left,Finset.sum_sub_distrib]

theorem pair_sub_right (u v w : ι → E) : pair u (v-w) = pair u v - pair u w := by
  rw [pair_comm,pair_sub_left,pair_comm v,pair_comm w]

theorem pair_add_left (u v w : ι → E) : pair (u+v) w = pair u w + pair v w := by
  simp only [pair,Pi.add_apply,inner_add_left,Finset.sum_add_distrib]

theorem pair_add_right (u v w : ι → E) : pair u (v+w) = pair u v + pair u w := by
  rw [pair_comm,pair_add_left,pair_comm v,pair_comm w]

theorem pair_sq (v : ι → E) : pair v v = ∑ i, ‖v i‖^2 := by
  simp only [pair,real_inner_self_eq_norm_sq]

theorem pair_nonneg (v : ι → E) : 0 ≤ pair v v := by
  rw [pair_sq]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem pair_diag [DecidableEq ι] (d : ι → ℝ) (v : ι → E) :
    pair v (act (diagonal d) v) = ∑ i, d i * ‖v i‖^2 := by
  rw [act_diag]
  simp only [pair,real_inner_smul_right,real_inner_self_eq_norm_sq]

theorem act_symm {A : Matrix ι ι ℝ} (ha : Aᵀ = A) (v w : ι → E) :
    pair v (act A w) = pair w (act A v) := by
  rw [pair_comm,act_trans,ha]


/-- A square root of the raised coefficient gives positivity on every
real inner product space. It can have more rows than columns. -/
theorem factor_nonneg {K : Matrix ι ι ℝ} {F : Matrix κ ι ℝ}
    (h : K = Fᵀ*F) (v : ι → E) : 0 ≤ pair v (act K v) := by
  rw [h,act_mul,← act_trans]
  exact pair_nonneg _

theorem complete_square [DecidableEq ι] {K L : Matrix ι ι ℝ}
    (hK : Kᵀ = K) (hL : K*L = 1) (hp : ∀ v : ι → E, 0 ≤ pair v (act K v))
    (v g : ι → E) :
    -pair g (act L g) ≤ pair v (act K v) - 2*pair v g := by
  have hh := hp (v - act L g)
  rw [act_sub_vec,← act_mul,hL,act_one,pair_sub_left,pair_sub_right,
    pair_sub_right,act_symm hK (act L g),← act_mul,hL,act_one,pair_comm (act L g) g] at hh
  linarith

theorem pair_bound (v w : ι → E) :
    2 * |pair v w| ≤ pair v v + pair w w := by
  have ha := pair_nonneg (v-w)
  have hb := pair_nonneg (v+w)
  rw [pair_sub_left,pair_sub_right,pair_sub_right,pair_comm w v] at ha
  rw [pair_add_left,pair_add_right,pair_add_right,pair_comm w v] at hb
  rcases le_total 0 (pair v w) with h|h
  · rw [abs_of_nonneg h]; linarith
  · rw [abs_of_nonpos h]; linarith

theorem quadratic_sum (A : Matrix ι ι ℝ) (v : ι → E) :
    pair v (act A v) = ∑ i, ∑ j, A i j * ⟪v i,v j⟫_ℝ := by
  simp only [pair,act,inner_sum,real_inner_smul_right]

theorem quadratic_orthogonal [DecidableEq ι] (A : Matrix ι ι ℝ) {v : ι → E} {a : ℝ}
    (hv : ∀ i j, ⟪v i,v j⟫_ℝ = if i = j then a else 0) :
    pair v (act A v) = a * A.trace := by
  rw [quadratic_sum]
  simp [hv,mul_ite,Matrix.trace,Finset.mul_sum,mul_comm]

end RegularCapacity.Spectral
end
