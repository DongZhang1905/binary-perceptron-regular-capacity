import RegularCapacity.FlowMatrix.Equivalent
import RegularCapacity.NormalGrid.Reserve

/-!
# Explicit rational data for both calls to the linear optimizer
-/
set_option autoImplicit false
section
namespace RegularCapacity.Lattice

open MeasureTheory Filter Topology Set
open FlowLP FlowMatrix GridObservation GridGame Mesh
open RationalGrid
open Exact (real)
open scoped NormalGrid
variable {n m k q : ℕ} {A : Solver} {D : ℝ → NormalGrid.Symbol q}
  {s w : Fin n → ℚ}

def step (q : ℕ) : ℚ := 1/q

def column (A : Solver) (m n q : ℕ) (w : Fin n → ℚ) :=
  col A (point 1) (NormalGrid.value q) (NormalGrid.prob q)
    (zeroAt q (show 1 ≤ 2 by decide)) (step q) (RationalGame.mesh m n) w

def rowLoss (A : Solver) (m n q : ℕ) (s w : Fin n → ℚ) :=
  loss A (point 0) (NormalGrid.value q) (NormalGrid.prob q)
    (zeroAt q (Nat.zero_le (16*m))) (step q)
    (coefficients q n (RationalGame.mesh m n)) s w

def routine (A : Solver) : RationalGame.Routine := fun m n s w =>
  (rowLoss A m n (granularity m n) s w,column A m n (granularity m n) w)

theorem step_eq (q : ℕ) : (step q:ℝ) = 1/(q:ℝ) := by simp [step]

theorem step_small (hq : 0 < q) : (step q:ℝ) ≤ 1 := by
  rw [step_eq,div_le_one (by positivity)]
  exact_mod_cast hq

theorem grid_eq (hm : 16 ≤ m) :
    (fun i => (RationalGame.mesh m (cut hm+1) i:ℝ)) = nodes m (cut hm) := by
  ext i
  rw [← RationalGame.size_eq hm,RationalGame.nodes hm]

theorem normal (hq : 0 < q) :
    ∃ D : ℝ → NormalGrid.Symbol q,
      Quant D (fun b => (NormalGrid.value q b:ℝ)) (step q:ℝ) ∧
      ∀ b, mass Smoothing.normal D b = (NormalGrid.prob q b:ℝ) := by
  obtain ⟨D,hm,hp,he⟩ := NormalGrid.coupling hq
  rw [step_eq]
  exact ⟨D,⟨by positivity,hm,he⟩,hp⟩

theorem column_result (hm : 16 ≤ m) (hA : Sound A) (hq : q = granularity m (cut hm+1))
    (hd : Quant D (fun b => (NormalGrid.value q b:ℝ)) (step q:ℝ))
    (hp : ∀ b, mass Smoothing.normal D b = (NormalGrid.prob q b:ℝ))
    {w : Fin (cut hm+1) → ℚ} (hw : real w ∈ simplex _) :
    ScaleGame.Column (nodes m (cut hm)) (ScaleGame.tolerance m) (real w)
        (real (column A m _ q w)) ∧ ∀ i, |real (column A m _ q w) i| ≤ 2 := by
  have hq' : 0 < q := hq.symm ▸ granularity_pos hm _
  have hv := columns hq'
  rw [← step_eq] at hv
  have ht : Times (cut hm+1) (fun i => (RationalGame.mesh m (cut hm+1) i:ℝ)) :=
    by rw [grid_eq hm]; exact times hm
  have hθ : ScaleGame.tolerance m / 2 ∈ Icc (0:ℝ) 1 := by
    obtain ⟨hh,hu⟩ := ScaleGame.precision hm
    constructor <;> linarith only [hh,hu]
  have hδ : (step q:ℝ) = accuracy m (cut hm+1) := by rw [step_eq,hq]; rfl
  have hg (i : ℕ) (hi : i < cut hm+1) :
      (4*(cut hm+1:ℕ)+3)*(step q:ℝ) ≤ ScaleGame.tolerance m / 2 *
        (1-(RationalGame.mesh m (cut hm+1) i:ℝ)) := by
    rw [hδ,congrFun (grid_eq hm) i]
    exact margin hm hi
  have ha := slack hm (cut hm+1)
  rw [← hδ] at ha
  have h := solveC hA hd hp hv ht hw hθ hg ha.1 ha.2 (ScaleGame.precision hm).2
  rw [grid_eq hm] at h
  exact h

end RegularCapacity.Lattice
end

/-!
# Eliminating the two abstract input specifications for the rational enclosure
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Lattice

open MeasureTheory Filter Topology Set
open FlowLP FlowMatrix GridObservation GridGame Mesh
open RationalGrid
open Exact (real)
open scoped NormalGrid
variable {n m k q : ℕ} {A : Solver} {D : ℝ → NormalGrid.Symbol q}
  {s w : Fin n → ℚ}

theorem input (hm : 16 ≤ m) (hA : Sound A) : RationalGame.Input hm (routine A) := by
  let n := cut hm + 1
  let q := granularity m n
  have hq : 0 < q := granularity_pos hm n
  obtain ⟨D,hd,hp⟩ := normal hq
  have hv := rows hq (16*m)
  rw [← step_eq] at hv
  push_cast at hv
  let C := coefficients q n (RationalGame.mesh m n)
  have hc : RowLP.Coeff (nodes m (cut hm)) (real C) (step q:ℝ) := by
    rw [step_eq]
    exact mesh_coeff hm hq
  have hL : (0:ℝ) ≤ 16*m := by positivity
  have hδ : (step q:ℝ) = accuracy m n := step_eq q
  have hT := RowLP.controlled hd hv (times hm).positive (times hm) (strict hm)
    hc (step_small hq) hL
  refine ⟨(step q:ℝ),_,hd.pos.le,(hδ.trans (accuracy_eq hm n)).le,hT,?_⟩
  intro s w _ hw
  obtain ⟨hf,hmin⟩ := solveR hA hd hp hv hL (times hm) (strict hm) hc s w
  obtain ⟨hcol,hsize⟩ := column_result hm hA (q := q) rfl hd hp hw
  exact ⟨hf,hmin,hcol,hsize⟩

theorem enclosure (hk : 0 < k) (hA : Sound A) :
    let p := RationalGame.enclose (routine A) k
    (p.1 : ℝ) ≤ Exact.value ∧ Exact.value ≤ (p.2 : ℝ) ∧ p.2 - p.1 ≤ 1/(k:ℚ) :=
  RationalGame.interval hk (input _ hA)

end RegularCapacity.Lattice
end
