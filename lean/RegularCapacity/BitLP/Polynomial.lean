import RegularCapacity.BitLP.Trajectory

/-!
# A polynomial bound for the total lengths of all LP inputs in the scan
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.BitLP

open MeasureTheory Filter Topology Set
open RationalGrid RationalGame Width
open Exact (real real_apply)
open FlowMatrix
variable {m n j l : ℕ} {A : Solver} {P : Program n} {b : ℚ}
variable {k : ℕ} {F G H T : ℕ → ℕ → ℕ}

theorem polynomial_encoding (hf : Poly F) (hg : Poly G) (hh : Poly H) (ht : Poly T) :
    Poly (fun p q => encoded (F p q) (G p q) (H p q) (T p q)) := by
  unfold encoded inequalities extra vars commonRows largest objectiveBits cellBits
    matrixBits commonBits driftBits
  repeat' first | assumption | exact Poly.const _ | apply Poly.add | apply Poly.mul

theorem polynomial_count : Poly (fun m n => HeightGame.iterations n m) := by
  unfold HeightGame.iterations
  dsimp only
  repeat' first | exact Poly.const _ | exact Poly.rows | exact Poly.cols |
    apply Poly.add | apply Poly.mul

theorem polynomial_states : Poly (fun m n => states n m) := by
  unfold states HeightGame.gain HeightGame.parameter HeightGame.inputSize
  repeat' first | exact polynomial_count | exact Poly.const _ | exact Poly.rows | exact Poly.cols |
    apply Poly.add | apply Poly.mul

theorem polynomial_bins (hf : Poly F) :
    Poly (fun m n => 2*NormalGrid.size (F m n)+1) := by
  unfold NormalGrid.size NormalGrid.rad NormalGrid.gran
  repeat' first | assumption | exact Poly.const _ | apply Poly.add | apply Poly.mul

theorem polynomial_resolution : Poly FlowLP.granularity := by
  unfold FlowLP.granularity
  repeat' first | exact Poly.const _ | exact Poly.rows | exact Poly.cols |
    apply Poly.add | apply Poly.mul

theorem polynomial_tables (hf : Poly F) : Poly (fun m n => table (F m n)) ∧
    Poly (fun m n => location (F m n)) := by
  have hs : Poly (fun m n => NormalGrid.size (F m n)) := by
    unfold NormalGrid.size NormalGrid.rad NormalGrid.gran
    repeat' first | assumption | exact Poly.const _ | apply Poly.mul
  have hd : Poly (fun m n => NormalGrid.degree (F m n)) :=
    .mul (.const _) (.pow _ hf)
  have hl : Poly (fun m n => location (F m n)) := by
    unfold location NormalGrid.gran
    repeat' first | assumption | exact Poly.const _ | apply Poly.add | apply Poly.mul
  refine ⟨?_,hl⟩
  unfold table powered denominator normalized
  repeat' first | assumption | exact Poly.const _ | apply Poly.add | apply Poly.mul

theorem polynomial_pair (hf : Poly F) : Poly (fun m n => bits m n (F m n)) := by
  obtain ⟨ht,hl⟩ := polynomial_tables hf
  have hv : Poly (fun m n => reserved m n (F m n)) := by
    unfold reserved
    repeat' first | assumption | exact polynomial_states | exact Poly.const _ | exact Poly.rows |
      exact Poly.cols | apply Poly.add | apply Poly.mul
  apply Poly.add <;> apply polynomial_encoding Poly.cols _ (polynomial_bins hf) hv
  all_goals repeat' first | assumption | exact Poly.const _ | exact Poly.rows | apply Poly.add |
    apply Poly.mul

def aggregate (m n : ℕ) :=
  (4*m+1)*HeightGame.iterations n m*(2 + bits m n (FlowLP.granularity m n))

theorem polynomial_aggregate : Poly aggregate :=
  .mul (.mul (.add (.mul (.const 4) .rows) (.const 1)) polynomial_count)
    (.add (.const 2) (polynomial_pair polynomial_resolution))

def scanLength (m n : ℕ) (A : Solver) :=
  ∑ i ∈ Finset.range (4*m+1), ∑ j ∈ Finset.range (HeightGame.iterations n m),
    (2+consumption m n A (RationalScan.trial m i) j)

theorem all_inputs (hm : 16 ≤ m) (hA : Sound A) :
    scanLength m (cut hm+1) A ≤ aggregate m (cut hm+1) := by
  let n := cut hm+1
  let c := bits m n (FlowLP.granularity m n)
  have hs (i : ℕ) (hi : i ∈ Finset.range (4*m+1)) :
      ∑ j ∈ Finset.range (HeightGame.iterations n m),
        (2+consumption m n A (RationalScan.trial m i) j) ≤ HeightGame.iterations n m * (2+c) := by
    have hb : (RationalScan.trial m i:ℝ) ∈ Icc 0 2 := by
      rw [RationalScan.point_cast]
      exact RationalScan.point_range hm (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    simpa using Finset.sum_le_sum (s := Finset.range (HeightGame.iterations n m)) fun j hj =>
      Nat.add_le_add_left (per_round hm hA hb (Finset.mem_range.mp hj).le) 2
  rw [scanLength,aggregate,mul_assoc]
  simpa using Finset.sum_le_sum hs

end RegularCapacity.BitLP
end

/-!
# A uniform polynomial in the inverse absolute error
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.BitLP

open MeasureTheory Filter Topology Set
open RationalGrid RationalGame Width
open Exact (real real_apply)
open FlowMatrix
variable {m n j l : ℕ} {A : Solver} {P : Program n} {b : ℚ}
variable {k : ℕ} {F G H T : ℕ → ℕ → ℕ}

theorem rounds_eq (m n : ℕ) :
    RationalGame.rounds n (tolerance m) (length m+3) = HeightGame.iterations n m := by
  rw [cast_rounds,tol,Rat.cast_add,Rat.cast_ofNat]
  simp only [length,Rat.cast_mul,Rat.cast_natCast,Rat.cast_ofNat]
  exact HeightGame.count n m

theorem aggregate_bound (hm : 16 ≤ m) : m + (cut hm+1) + 1 ≤ m^2+m+3 := by
  have := RationalGrid.polynomial hm
  omega

theorem scan_bound :
    ∃ c d : ℕ, ∀ k : ℕ, 0 < k → ∀ A : Solver, Sound A →
      scanLength (64*k) (RationalGame.size (64*k)) A ≤ c*k^d := by
  obtain ⟨c,d,h⟩ := polynomial_aggregate.bound
  refine ⟨c*4163^d,2*d,fun k hk A hA => ?_⟩
  have hm : 16 ≤ 64*k := by omega
  have ht : (64*k)^2+64*k+3 ≤ 4163*k^2 := by
    nlinarith only [show 1 ≤ k from hk, Nat.mul_le_mul_left k hk]
  rw [size_eq hm,pow_mul,mul_assoc,← mul_pow]
  exact (all_inputs hm hA).trans ((h _ _).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ((aggregate_bound hm).trans ht) _)))

theorem reduction :
    ∃ c d : ℕ, ∀ k : ℕ, 0 < k → ∀ A : Solver, Sound A →
      let p := RationalGame.enclose (Lattice.routine A) k
      (p.1 : ℝ) ≤ Exact.value ∧ Exact.value ≤ (p.2 : ℝ) ∧ p.2 - p.1 ≤ 1/(k:ℚ) ∧
      scanLength (64*k) (RationalGame.size (64*k)) A ≤ c*k^d := by
  obtain ⟨c,d,h⟩ := scan_bound
  refine ⟨c,d,fun k hk A ha => ?_⟩
  obtain ⟨hl,hr,he⟩ := Lattice.enclosure hk ha
  exact ⟨hl,hr,he,h k hk A ha⟩

end RegularCapacity.BitLP
end
