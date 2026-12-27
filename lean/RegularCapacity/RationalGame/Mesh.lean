import RegularCapacity.RationalGame.Iterate

/-!
# Computing the geometric time mesh without a real logarithm
-/
set_option autoImplicit false
section
namespace RegularCapacity.RationalGame

open MeasureTheory Filter Topology Set
open Exact (V real real_apply save save_eq)
variable {n k j m : ℕ} {v w : V n} {b ε D : ℚ}

def earlier (m : ℕ) : Finset ℕ := (Finset.range (m^2+2)).filter
  (fun i => 1/(m:ℚ)^4 < (1-1/(m:ℚ))^i)

def size (m : ℕ) := (earlier m).card + 1

def mesh (m n i : ℕ) : ℚ := if i < n then 1-(1-1/(m:ℚ))^i else 1

def length (m : ℕ) : ℚ := 16*m

def tolerance (m : ℕ) : ℚ := (1/(m:ℚ)^9)/16

open RationalGrid

theorem earlier_iff (hm : 16 ≤ m) (i : ℕ) : i ∈ earlier m ↔ i < cut hm := by
  have he : 1/(m:ℚ)^4 < (1-1/(m:ℚ))^i ↔ target m < ratio m ^ i := by
    rw [← Rat.cast_lt (K := ℝ)]
    simp [target,ratio]
  rw [earlier,Finset.mem_filter,Finset.mem_range,he]
  constructor
  · rintro ⟨_,h⟩
    by_contra! hn
    exact h.not_ge ((pow_le_pow_of_le_one (RationalGrid.range hm).1.le
      (RationalGrid.range hm).2.le hn).trans (hits hm))
  intro h
  exact ⟨by have := polynomial hm;omega,lt_of_not_ge (Nat.find_min (cutoff_exists hm) h)⟩

theorem size_eq (hm : 16 ≤ m) : size m = cut hm+1 := by
  have he : earlier m = Finset.range (cut hm) :=
    Finset.ext fun _ => (earlier_iff hm _).trans Finset.mem_range.symm
  rw [size,he,Finset.card_range]

theorem nodes (hm : 16 ≤ m) (i : ℕ) :
    (mesh m (size m) i : ℝ) = RationalGrid.nodes m (cut hm) i := by
  simp only [size_eq hm,mesh,Nat.lt_succ_iff,RationalGrid.nodes]
  split <;> simp [ratio]

theorem tol (m : ℕ) : (tolerance m : ℝ) = ScaleGame.tolerance m := by
  simp [tolerance,ScaleGame.tolerance]

end RegularCapacity.RationalGame
end

/-!
# Rational enclosure from programs on the computed finite grid
-/
set_option autoImplicit false
section
namespace RegularCapacity.RationalGame

open MeasureTheory Filter Topology Set
open Exact (V real real_apply save save_eq)
variable {n k j m : ℕ} {v w : V n} {b ε D : ℚ}

abbrev Routine := (m n : ℕ) → Program n

def scores (A : Routine) (m i : ℕ) :=
  solve (RationalScan.trial m i) (tolerance m) (length m+3) (A m (size m))

def enclose (A : Routine) (k : ℕ) := RationalScan.estimate (64*k) 0 (scores A (64*k))

open GridObservation RationalGrid ScaleGame

variable {A : Routine}

/-- Only the two finite program specifications on this mesh remain as inputs. -/
def Input (hm : 16 ≤ m) (A : Routine) :=
  let n := cut hm+1
  let L : ℝ := 16*m
  let ε := ScaleGame.tolerance m
  ∃ (δ : ℝ) (T : Set (Fin n → ℝ)), 0 ≤ δ ∧ δ ≤ ε^4/(16*(4*n+3)*(L+3)^3) ∧
    Controlled (row (times hm).positive) (endpoint (times hm) (strict hm)) L (L+3) δ T ∧
    Correct (RationalGrid.nodes m (cut hm)) T ε (L+3) (A m n)

theorem valid (hm : 16 ≤ m) (hi : Input hm A) :
    RationalScan.Valid hm 0 (scores A m) := by
  obtain ⟨δ,T,hδ,hδ',hT,hc⟩ := hi
  intro i _ hi
  have hb : (RationalScan.trial m i : ℝ) ∈ Icc (0:ℝ) 2 := by
    rw [RationalScan.point_cast]
    exact RationalScan.point_range hm hi
  have he : (tolerance m : ℝ) ∈ Ioc (0:ℝ) 1 := by rw [tol];exact precision hm
  have hd : ((length m+3:ℚ):ℝ) = 16*(m:ℝ)+3 := by simp [length]
  have hh := sound (times hm) he hb (show (0:ℝ) ≤ 16*m by positivity)
    (endpoint_bound (times hm) (strict hm)) hd hδ (by rw [tol];exact hδ') hT
    (P := A m (cut hm+1)) (by rw [tol,hd];exact hc)
  rw [RationalScan.point_cast,tol] at hh
  rw [RationalScan.Accurate,scores,size_eq hm]
  refine hh.trans ?_
  rw [ScaleGame.tolerance,RationalScan.error]
  linarith only [show 0 ≤ 1/(m:ℝ)^9 by positivity]

theorem interval (hk : 0 < k) (h : Input (m := 64*k) (by omega) A) :
    let p := enclose A k
    (p.1 : ℝ) ≤ Exact.value ∧ Exact.value ≤ (p.2 : ℝ) ∧ p.2-p.1 ≤ 1/(k:ℚ) :=
  RationalScan.rational_interval hk _ (valid _ h)

end RegularCapacity.RationalGame
end
