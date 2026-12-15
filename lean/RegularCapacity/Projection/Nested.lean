import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-!
# A strong limit in nested closed convex sets

Take the nearest point to zero in each set. The squared norm gap
controls squared distance, so these points form a Cauchy sequence.
Only a bounded witness in each set is needed.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Projection

open Filter Topology

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem nearest_zero {S : Set H} (hn : S.Nonempty) (hc : IsClosed S) (hv : Convex ℝ S) :
    ∃ x ∈ S, ∀ y ∈ S, ‖y-x‖^2 ≤ ‖y‖^2 - ‖x‖^2 := by
  obtain ⟨x,hx,h⟩ := exists_norm_eq_iInf_of_complete_convex hn hc.isComplete hv 0
  refine ⟨x,hx,?_⟩
  intro y hy
  have he := (norm_eq_iInf_iff_real_inner_le_zero hv hx).mp h y hy
  rw [zero_sub,inner_neg_left,inner_sub_right,real_inner_self_eq_norm_sq,
    real_inner_comm] at he
  rw [norm_sub_sq_real]
  linarith

theorem nested_limit {S : ℕ → Set H} {B : ℝ}
    (hc : ∀ n, IsClosed (S n)) (hv : ∀ n, Convex ℝ (S n))
    (hs : Antitone S) (hb : ∀ n, ∃ x ∈ S n, ‖x‖^2 ≤ B) :
    ∃ x, ∀ n, x ∈ S n := by
  have hn (n : ℕ) : (S n).Nonempty := (hb n).imp (fun _ h => h.1)
  choose x hx hmin using fun n => nearest_zero (hn n) (hc n) (hv n)
  let u := fun n => ‖x n‖^2
  have hgap {i j} (hij : i ≤ j) : dist (x j) (x i)^2 ≤ u j-u i := by
    rw [dist_eq_norm]
    exact hmin i _ (hs hij (hx j))
  have hm : Monotone u := fun i j hij =>
    sub_nonneg.mp ((sq_nonneg _).trans (hgap hij))
  have hu : BddAbove (Set.range u) := by
    refine ⟨B,Set.forall_mem_range.mpr ?_⟩
    intro n
    obtain ⟨y,hy,hy'⟩ := hb n
    exact (sub_nonneg.mp ((sq_nonneg _).trans (hmin n y hy))).trans hy'
  have ht := (tendsto_atTop_ciSup hm hu).cauchySeq
  have hcc : CauchySeq x := by
    rw [Metric.cauchySeq_iff]
    intro ε he
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp ht (ε^2) (sq_pos_of_pos he)
    have haux {i j} (hi : N ≤ i) (hj : N ≤ j) (hij : i ≤ j) :
        dist (x j) (x i) < ε := by
      have h := hN j hj i hi
      rw [Real.dist_eq] at h
      exact (sq_lt_sq₀ dist_nonneg he.le).mp
        ((hgap hij).trans_lt ((le_abs_self _).trans_lt h))
    refine ⟨N,?_⟩
    intro i hi j hj
    rcases le_total i j with h|h
    · rw [dist_comm]
      exact haux hi hj h
    exact haux hj hi h
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete hcc
  exact ⟨y,fun n => (hc n).mem_of_tendsto hy
    ((eventually_ge_atTop n).mono fun i hi => hs hi (hx i))⟩

end RegularCapacity.Projection
end
