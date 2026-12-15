import RegularCapacity.Endpoint.Dual
import RegularCapacity.Spectral.Sequences

/-!
# Dual tests on a frozen clock block

The drift and row tests share one column budget. The remainder is the
positive part of the spectral error, which tends to zero on the events
constructed in Spectral.Sequences.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Endpoint

open Spectral

open Matrix MeasureTheory

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {n P p T t : ℝ}

theorem sq_avg_mul (n : ℝ) (f g : ι → ℝ) :
    (avg n (fun i => f i*g i))^2 ≤ avg n (fun i => f i^2)*avg n (fun i => g i^2) := by
  simp only [avg,div_pow,div_mul_div_comm,← sq]
  exact div_le_div_of_nonneg_right (Finset.sum_mul_sq_le_sq_mul_sq _ f g) (sq_nonneg n)

theorem column_test {w z : κ → ℝ} (hw : ∀ j, 0 ≤ w j) (hz : ∀ j, 0 < z j)
    (n : ℝ) : (avg n (fun j => √(w j)))^2 ≤ avg n z * avg n (fun j => w j/z j) := by
  have hf (j) : √(z j)*√(w j/z j) = √(w j) := by
    rw [← Real.sqrt_mul (hz j).le,mul_div_cancel₀ _ (hz j).ne']
  simpa only [hf,Real.sq_sqrt (hz _).le,Real.sq_sqrt (div_nonneg (hw _) (hz _).le)]
    using sq_avg_mul n (fun j => √(z j)) (fun j => √(w j/z j))

theorem drift_test {b : ι → ℝ} (hn : 0 < n) (hp : 0 ≤ P) (hb : P = 0 → ∀ i, b i = 0)
    (l : ι → ℝ) : avg n (fun i => 2*l i*b i-P*l i^2) ≤ energy b/(n*P) := by
  apply (avg_mono hn.le (fun i => drift_dual hp (fun hz => hb hz i) (l i))).trans
  rw [avg_div,energy,avg,div_div]

theorem variance_test {R d : ι → ℝ} (hn : 0 < n) (hp : 0 < p)
    (hs : 0 ≤ T) (hr : ∀ i, 0 ≤ R i) (hd : ∀ i, 0 ≤ d i) :
    avg n (fun i => weight (d i)*(p*T)-d i*(p*R i))/p ≤
      avg n (fun i => loss T (R i)) := by
  rw [← avg_div]
  apply avg_mono hn.le
  intro i
  rw [show (weight (d i)*(p*T)-d i*(p*R i))/p = weight (d i)*T-d i*R i by
    field_simp]
  exact variance_dual hs (hr i) (hd i)

variable [DecidableEq ι] [DecidableEq κ]
variable {S : Type*} [MeasurableSpace S] {μ : Measure S} [IsFiniteMeasure μ]
variable {V : S → Matrix κ (ι × κ) ℝ} {A : Matrix ι κ ℝ}

omit [DecidableEq ι] [DecidableEq κ] [Fintype ι] in
theorem zero_drift (hz : μ.real Set.univ = 0) (i : ι) :
    integratedDrift μ n V i = 0 := by
  have he := Measure.measure_univ_eq_zero.mp ((measureReal_eq_zero_iff (measure_ne_top μ Set.univ)).mp hz)
  simp [integratedDrift,he]

theorem frozen_block (hn : 0 < n) (hp : 0 < p) (hv : SquareIntegrable μ V)
    (A : Matrix ι κ ℝ) (x : κ → ℝ) (l : ι → ℝ)
    {d : ι → ℝ} {z : κ → ℝ} (hd : ∀ i, 0 ≤ d i) (hz : ∀ j, 0 < z j) :
    let P := μ.real Set.univ
    let W := integratedGram μ V
    let b := integratedDrift μ n V
    let R := integratedRow μ n V A x
    let S₀ := W.trace/n + energy x/n*P
    avg n (fun i => 2*l i*b i-P*l i^2) +
      avg n (fun i => weight (d i)*(p*S₀)-d i*(p*R i))/p ≤
      avg n z * avg n (fun j => W j j/z j) + intervalError μ n V A x := by
  intro P W b R S₀
  have hw (j) : 0 ≤ W j j := by unfold W; rw [gram_diag hv]; positivity
  have ht : 0 ≤ W.trace := Finset.sum_nonneg (fun j _ => hw j)
  have hP : 0 ≤ P := measureReal_nonneg
  have hS : 0 ≤ S₀ := add_nonneg (div_nonneg ht hn.le)
    (mul_nonneg (div_nonneg (energy_nonneg x) hn.le) hP)
  have hr (i) : 0 ≤ R i := by
    unfold R; rw [← integrated_row_eq hv]
    positivity
  apply (add_le_add (drift_test (b := b) hn hP (fun hh => zero_drift hh) l)
    (variance_test hn hp hS hr hd)).trans
  apply le_trans _ (add_le_add_left (column_test hw hz n) _)
  exact sub_le_iff_le_add'.mp (le_max_right _ _)

end RegularCapacity.Endpoint
end
