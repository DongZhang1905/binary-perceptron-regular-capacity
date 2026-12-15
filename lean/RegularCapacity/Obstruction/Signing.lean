import RegularCapacity.Spectral.Distance
import RegularCapacity.Endpoint.Wrapping

/-!
# Distance to a signing and average violation

The vector and matrix norms use the same normalization as the
spectral argument. The design argument is already divided by √n.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Obstruction

open Matrix MeasureTheory Filter Topology
open Spectral

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {m n L : ℝ} {A B : Matrix ι κ ℝ} {x y : κ → ℝ}
open Endpoint

def length (x : κ → ℝ) := √(energy x)
def gap (x y : κ → ℝ) := length (x-y)
def normF (A : Matrix ι κ ℝ) := √(frobSq A)
def violation (m : ℝ) (x : ι → ℝ) := (∑ i, negative (x i))/m
def signing (s : κ → Bool) (j : κ) : ℝ := if s j then 1 else -1

theorem length_nonneg (x : κ → ℝ) : 0 ≤ length x := Real.sqrt_nonneg _

theorem length_sq (x : κ → ℝ) : length x^2 = energy x :=
  Real.sq_sqrt (energy_nonneg _)

theorem gap_comm (x y : κ → ℝ) : gap x y = gap y x := by
  have he : energy (x-y) = energy (y-x) :=
    Finset.sum_congr rfl fun j _ => by simp only [Pi.sub_apply]; ring
  rw [gap,gap,length,length,he]

theorem triangle (x y z : κ → ℝ) : gap x z ≤ gap x y+gap y z := by
  rw [gap,show x-z = x-y+(y-z) by abel]
  exact energy_triangle _ _

theorem near_length (x y : κ → ℝ) : length x ≤ gap x y+length y := by
  conv_lhs => rw [← sub_add_cancel x y]
  exact energy_triangle _ _

omit [Fintype κ] in
theorem abs_signing (s : κ → Bool) (j : κ) : |signing s j| = 1 := by
  unfold signing
  split <;> norm_num

theorem energy_signing (s : κ → Bool) : energy (signing s) = (Fintype.card κ : ℝ) := by
  have h (j) : signing s j^2 = 1 := by rw [← sq_abs,abs_signing,one_pow]
  simp [energy,h]

theorem signed_length (s : κ → Bool) : length (signing s) = √(Fintype.card κ : ℝ) := by
  rw [length,energy_signing]

theorem action (A : Matrix ι κ ℝ) (x : κ → ℝ) :
    length (A *ᵥ x) ≤ normF A*length x := by
  rw [length,normF,length,← Real.sqrt_mul (frobSq_nonneg _)]
  apply Real.sqrt_le_sqrt
  rw [← frobSq_transpose A,frobSq,Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => sq_dot_le (A i) x

theorem bounded {K : ℝ} (h : Bound A K) (hk : 0 ≤ K) (x : κ → ℝ) :
    length (A *ᵥ x) ≤ √K*length x := by
  rw [length,length,← Real.sqrt_mul hk]
  exact Real.sqrt_le_sqrt (h _)

theorem mean_le (x : ι → ℝ) :
    (∑ i, |x i|) ≤ √(Fintype.card ι : ℝ)*length x := by
  have h := sq_dot_le (fun _ : ι => (1:ℝ)) (fun i => |x i|)
  simp only [energy,dotProduct,one_mul,one_pow,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,mul_one,sq_abs] at h
  rw [length,← Real.sqrt_mul (by positivity : 0 ≤ (Fintype.card ι : ℝ))]
  exact (le_abs_self _).trans (Real.abs_le_sqrt h)

theorem violation_nonneg (hm : 0 < m) (x : ι → ℝ) : 0 ≤ violation m x :=
  div_nonneg (Finset.sum_nonneg fun _ _ => le_max_left _ _) hm.le

theorem violation_triangle (hm : 0 < m) (hc : (Fintype.card ι : ℝ) = m)
    (x y : ι → ℝ) : violation m x ≤ violation m y+gap x y/√m := by
  have he : (∑ i, negative (x i)) ≤ (∑ i, negative (y i)) + ∑ i, |(x-y) i| := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [Pi.sub_apply]
    have hn : 0 ≤ negative (y i) := le_max_left _ _
    apply max_le (add_nonneg hn (abs_nonneg _))
    linarith [show -y i ≤ negative (y i) from le_max_right _ _,neg_le_abs (x i-y i)]
  have ht := mean_le (x-y)
  rw [hc] at ht
  apply (div_le_div_of_nonneg_right (he.trans (add_le_add le_rfl ht)) hm.le).trans
  rw [add_div,violation,gap]
  apply le_of_eq
  congr 1
  field_simp
  rw [Real.sq_sqrt hm.le,mul_comm]
end RegularCapacity.Obstruction
end
