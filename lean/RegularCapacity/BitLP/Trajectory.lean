import RegularCapacity.BitLP.Matrix

/-!
# Input width at every actual call of the rational algorithm
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.BitLP

open MeasureTheory Filter Topology Set
open RationalGrid RationalGame Width
open Exact (real real_apply)
open FlowMatrix
variable {m n j l : ℕ} {A : Solver} {P : Program n} {b : ℚ}

def states (n m : ℕ) := HeightGame.inputSize m+n +
  HeightGame.iterations n m * HeightGame.gain n (HeightGame.parameter n (HeightGame.inputSize m))

abbrev scalesAt (m : ℕ) (b : ℚ) (P : Program n) :=
  S b (tolerance m) (length m+3) P

abbrev weightsAt (m : ℕ) (b : ℚ) (P : Program n) :=
  W b (tolerance m) (length m+3) P

theorem budget (hm : 16 ≤ m) {R : Routine} (hh : Input hm R) (hb : (b:ℝ) ∈ Icc 0 2)
    (hj : j ≤ HeightGame.iterations (cut hm+1) m) :
    let P := R m (cut hm+1)
    (∀ i, Small (states (cut hm+1) m) (scalesAt m b P j i)) ∧
    (∀ i, Small (states (cut hm+1) m) (weightsAt m b P j i)) := by
  let n := cut hm + 1
  let P := R m n
  let e := tolerance m
  let d := length m + 3
  have hD : (d:ℝ) = 16*(m:ℝ)+3 := by simp [d,length]
  have he : (e:ℝ) = ScaleGame.tolerance m := tol m
  have hL : (0:ℝ) ≤ 16*m := by positivity
  have hp := ScaleGame.setting (ScaleGame.precision hm)
    (show 1 ≤ 16*(m:ℝ)+3 by linarith)
  have hle : (e:ℝ) ≤ d := by rw [he,hD];exact hp.small.trans hp.large
  have hr := run_ok (times hm).positive hle b P j
  rw [he,hD] at hr
  obtain ⟨δ,T,_,_,hT,hc⟩ := hh
  have ht (k : ℕ) (hk : k < j) : Regret.Programs (nodes m (cut hm)) T
      (ScaleGame.tolerance m) (real (scalesAt m b P k)) (real (weightsAt m b P k))
      (real (E b e d P k)) (real (G b e d P k)) := by
    obtain ⟨hs,hw⟩ := Regret.valid hp (times hm).positive hr hk.le
    exact hc _ _ hs hw
  have hu : Sized (HeightGame.inputSize m+n) (real (S b e d P 0)) := by
    simp only [S,run,Exact.settle,RationalGame.start,Exact.fetch_ofFn]
    change Sized _ (fun _ : Fin n => (e:ℝ))
    rw [he]
    exact ((HeightGame.threshold m).repeat _).mono (Nat.le_add_right _ _)
  have hw : Sized (HeightGame.inputSize m+n) (real (W b e d P 0)) := by
    simp only [W,run,Exact.settle,RationalGame.start,Exact.fetch_ofFn]
    have h : Fits n ((1/(n:ℚ):ℚ):ℝ) := by simpa using (Width.nat n).inv
    exact (h.repeat _).mono (Nat.le_add_left _ _)
  obtain ⟨hs,hw'⟩ := HeightGame.trajectory (times hm).positive hp (HeightGame.standard n m)
    hb hr (fun k hk => hT.bounds _ (ht k hk).feasible)
    (fun k hk => (ht k hk).size) hu hw le_rfl
  have hu' : HeightGame.inputSize m+n + j * HeightGame.gain n
      (HeightGame.parameter n (HeightGame.inputSize m)) ≤ states n m :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _
  exact ⟨fun i => (hs.mono hu').get i,fun i => (hw'.mono hu').get i⟩

end RegularCapacity.BitLP
end

/-!
# Combined input length for a pair of actual calls to the optimizer
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.BitLP

open MeasureTheory Filter Topology Set
open RationalGrid RationalGame Width
open Exact (real real_apply)
open FlowMatrix
variable {m n j l : ℕ} {A : Solver} {P : Program n} {b : ℚ}
open RegularCapacity.Lattice (Index point coefficients zeroAt)
variable {q : ℕ} {s w : Fin n → ℚ}

def reserved (m n q : ℕ) := states n m + location q + table q +
  (16*m*q+q+1) + (2*q+q+1+1) + (q+q) + (n*(m+1)+1)

def bits (m n q : ℕ) :=
  let b := 2*NormalGrid.size q+1
  let t := reserved m n q
  encoded n (16*m*q+1) b t + encoded n (2*q+1) b t

def rowLength (m n q : ℕ) (s w : Fin n → ℚ) :=
  inputLength (FlowMatrix.rows (point 0) (NormalGrid.prob q)
    (zeroAt q (Nat.zero_le (16*m))) (Lattice.step q))
    (minimize (point 0) (NormalGrid.value q) (coefficients q n (mesh m n)) s w)

def columnLength (m n q : ℕ) (w : Fin n → ℚ) :=
  inputLength (columns (point 1) (NormalGrid.prob q)
    (zeroAt q (show 1 ≤ 2 by decide)) (Lattice.step q) (mesh m n))
    (maximize (point 1) (NormalGrid.value q) w)

theorem symbol_count (q : ℕ) : Fintype.card (NormalGrid.Symbol q) = 2*NormalGrid.size q+1 := by
  simp [NormalGrid.Symbol,NormalGrid.Bin]

theorem both (hm : 16 ≤ m) (hq : 0 < q) {s w : Fin (cut hm+1) → ℚ}
    (hs : ∀ i, Small (states (cut hm+1) m) (s i))
    (hw : ∀ i, Small (states (cut hm+1) m) (w i)) :
    rowLength m _ q s w + columnLength m _ q w ≤ bits m (cut hm+1) q := by
  let n := cut hm+1
  let t := reserved m n q
  have hv (b : NormalGrid.Symbol q) : Small t (NormalGrid.value q b) :=
    (value_bound q b).mono (by unfold t reserved;omega)
  have hp (b : NormalGrid.Symbol q) : Small t (NormalGrid.prob q b) :=
    (probability q b).mono (by unfold t reserved;omega)
  have ht : states n m ≤ t := by unfold t reserved;omega
  have hd : Small t (Lattice.step q) := (reciprocal q).mono (by unfold t reserved;omega)
  have hr (x : Index (16*m) q) : Small t (point 0 x) :=
    (point_bound _ _ _ x).mono (by unfold t reserved;omega)
  have hc (x : Index 2 q) : Small t (point 1 x) :=
    (point_bound _ _ _ x).mono (by unfold t reserved;omega)
  have ha := rows_bound hr hv hp hd
    (fun i => (length_bound hm hq i).mono (show q+q ≤ t by unfold t reserved;omega))
    (fun i => (hs i).mono ht) (fun i => (hw i).mono ht) (zeroAt q (Nat.zero_le (16*m)))
  have hb := columns_bound hc hv hp hd (fun i hi =>
    (time_bound (m := m) (n := cut hm+1) (i := i) hi).mono
      (show n*(m+1)+1 ≤ t by unfold t reserved;omega))
    (fun i => (hw i).mono ht) (zeroAt q (show 1 ≤ 2 by decide))
  simp only [symbol_count,Index,Fintype.card_fin] at ha hb
  exact Nat.add_le_add ha hb

def consumption (m n : ℕ) (A : Solver) (b : ℚ) (j : ℕ) :=
  let s := scalesAt m b (Lattice.routine A m n) j
  let w := weightsAt m b (Lattice.routine A m n) j
  let q := FlowLP.granularity m n
  rowLength m n q s w + columnLength m n q w

theorem per_round (hm : 16 ≤ m) (hA : Sound A) (hb : (b:ℝ) ∈ Icc 0 2)
    (hj : j ≤ HeightGame.iterations (cut hm+1) m) :
    consumption m (cut hm+1) A b j ≤ bits m (cut hm+1) (FlowLP.granularity m (cut hm+1)) :=
  both hm (FlowLP.granularity_pos hm _) (budget hm (Lattice.input hm hA) hb hj).1
    (budget hm (Lattice.input hm hA) hb hj).2

end RegularCapacity.BitLP
end
