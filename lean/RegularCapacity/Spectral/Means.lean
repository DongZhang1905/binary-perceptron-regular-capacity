import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rectangular averages

The row and column sums in the joint spectral bound are both divided
by the number of columns. The index type of the summand need not have
this cardinality.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Spectral

variable {ι : Type*} [Fintype ι] {n a : ℝ} {f g : ι → ℝ}

def avg (n : ℝ) (f : ι → ℝ) : ℝ := (∑ i, f i) / n

theorem avg_congr (n : ℝ) (he : ∀ i, f i = g i) : avg n f = avg n g :=
  congrArg _ (funext he)

theorem avg_mono (hn : 0 ≤ n) (he : ∀ i, f i ≤ g i) : avg n f ≤ avg n g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => he i) hn

theorem avg_nonneg (hn : 0 ≤ n) (he : ∀ i, 0 ≤ f i) : 0 ≤ avg n f :=
  div_nonneg (Finset.sum_nonneg fun i _ => he i) hn

theorem avg_const (n a : ℝ) :
    avg n (fun _ : ι => a) = (Fintype.card ι : ℝ) / n * a := by
  simp [avg]
  ring

theorem avg_const_of_card (hn : 0 < n) (hc : (Fintype.card ι : ℝ) = n) (a : ℝ) :
    avg n (fun _ : ι => a) = a := by rw [avg_const,hc,div_self hn.ne',one_mul]

theorem avg_add (n : ℝ) (f g : ι → ℝ) :
    avg n (fun i => f i + g i) = avg n f + avg n g := by
  rw [avg,Finset.sum_add_distrib,add_div]
  rfl

theorem avg_sub (n : ℝ) (f g : ι → ℝ) :
    avg n (fun i => f i - g i) = avg n f - avg n g := by
  rw [avg,Finset.sum_sub_distrib,sub_div]
  rfl

theorem avg_mul (n a : ℝ) (f : ι → ℝ) :
    avg n (fun i => a * f i) = a * avg n f := by
  rw [avg,← Finset.mul_sum,mul_div_assoc]
  rfl

theorem avg_mul_right (n a : ℝ) (f : ι → ℝ) :
    avg n (fun i => f i * a) = avg n f * a := by
  simp only [avg, ← Finset.sum_mul]
  ring

theorem avg_div (n a : ℝ) (f : ι → ℝ) :
    avg n (fun i => f i / a) = avg n f / a := by
  simp only [div_eq_mul_inv,avg_mul_right]

theorem sq_avg_le (hn : 0 < n) (hc : (Fintype.card ι : ℝ) = n) (f : ι → ℝ) :
    (avg n f)^2 ≤ avg n (fun i => f i ^ 2) := by
  have hi := avg_mono hn.le (fun i => show 2 * avg n f * f i ≤ f i^2 + (avg n f)^2
    by nlinarith [sq_nonneg (f i - avg n f)])
  rw [avg_mul,avg_add,avg_const_of_card hn hc] at hi
  linarith

theorem avg_le_one (hn : 0 < n) (hc : (Fintype.card ι : ℝ) = n)
    (hf : avg n (fun i => f i ^ 2) ≤ 1) : avg n f ≤ 1 := by
  nlinarith [sq_avg_le hn hc f]


/-- Normalize the square roots by the mean even when all entries vanish. -/
def rootWeight (n : ℝ) (w : ι → ℝ) (i : ι) := √(w i / avg n w)

theorem avg_zero (hn : 0 < n) (hf : ∀ i, 0 ≤ f i) (he : avg n f = 0) (i : ι) :
    f i = 0 := by
  have ht : (∑ j, f j) = 0 := by
    have := (div_eq_iff hn.ne').mp he
    simpa using this
  exact le_antisymm ((Finset.single_le_sum (f := f) (fun j _ => hf j)
    (Finset.mem_univ i)).trans ht.le) (hf i)

theorem normalized_root (hn : 0 < n) (hf : ∀ i, 0 ≤ f i) :
    (∀ i, 0 ≤ rootWeight n f i) ∧
    avg n (fun i => (rootWeight n f i)^2) ≤ 1 ∧
    (∀ i, f i = avg n f * (rootWeight n f i)^2) ∧
    (avg n fun i => √(f i))^2 = avg n f * (avg n (rootWeight n f))^2 := by
  have ht := avg_nonneg hn.le hf
  have hr : ∀ i, rootWeight n f i ^ 2 = f i / avg n f :=
    fun i => Real.sq_sqrt (div_nonneg (hf i) ht)
  have he : ∀ i, f i = avg n f * (rootWeight n f i)^2 := by
    intro i
    rw [hr]
    rcases ht.eq_or_lt with h|h
    · rw [avg_zero hn hf h.symm i,zero_div,mul_zero]
    · exact (mul_div_cancel₀ _ h.ne').symm
  refine ⟨fun i => Real.sqrt_nonneg _,?_,he,?_⟩
  · rw [avg_congr n hr,avg_div]
    rcases ht.eq_or_lt with h|h
    · simp [← h]
    · exact (div_self h.ne').le
  · have hv : ∀ i, √(f i) = √(avg n f) * rootWeight n f i := by
      intro i
      conv_lhs => rw [he i]
      rw [Real.sqrt_mul ht,Real.sqrt_sq (show 0 ≤ rootWeight n f i from Real.sqrt_nonneg _)]
    rw [avg_congr n hv,avg_mul,mul_pow,Real.sq_sqrt ht]

end RegularCapacity.Spectral
end
