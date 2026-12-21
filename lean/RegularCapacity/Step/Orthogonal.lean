import RegularCapacity.Step.Calculus

/-!
# Exact summation of second moments for disjoint martingale differences
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Step

open MeasureTheory Filter Topology Set
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem serial {D : ℕ → Ω → ℝ} {n : ℕ}
    (hi : ∀ k < n, MemLp (D k) 2 μ)
    (hp : ∀ k < n, ∀ i < k, pair μ (D i) (D k) = 0) :
    second μ (∑ k ∈ Finset.range n, D k) = ∑ k ∈ Finset.range n, second μ (D k) := by
  induction n with
  | zero => simp [second]
  | succ n ih =>
    have hl (k) (hk : k ∈ Finset.range n) :=
      hi k (Nat.lt_succ_of_lt (Finset.mem_range.mp hk))
    have ht := hi n n.lt_succ_self
    have hc : pair μ (∑ k ∈ Finset.range n, D k) (D n) = 0 := by
      rw [pair,Finset.sum_mul]
      simp only [Finset.sum_apply]
      rw [integral_finsetSum _ (fun i h => (hl i h).integrable_mul ht)]
      exact Finset.sum_eq_zero fun i h => hp n n.lt_succ_self i (Finset.mem_range.mp h)
    rw [Finset.sum_range_succ,Finset.sum_range_succ,plus (memLp_finsetSum' _ hl) ht,
      hc,ih (fun i h => hi i (Nat.lt_succ_of_lt h)) (fun i h => hp i (Nat.lt_succ_of_lt h)),
      mul_zero,add_zero]

end RegularCapacity.Step
end
