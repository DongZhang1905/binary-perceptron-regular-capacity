import RegularCapacity.RationalGame.Project

/-!
# An executable rational loop parameterized by the two optimization routines
-/
set_option autoImplicit false
section
namespace RegularCapacity.RationalGame

open MeasureTheory Filter Topology Set
open Exact (V real real_apply save save_eq)
variable {n k j m : ℕ} {v w : V n} {b ε D : ℚ}
open Exact (Block fetch fetch_ofFn settle settle_eq)
open ScaleGame
variable {s e g : V n}

abbrev Program (n : ℕ) := V n → V n → V n × V n

structure State (n : ℕ) where
  s : Block n
  w : Block n
  total : ℚ
  deriving DecidableEq

def start (n : ℕ) (ε : ℚ) : State n :=
  ⟨Vector.ofFn (fun _ => ε),Vector.ofFn (fun _ => 1/(n:ℚ)),0⟩

def step (b ε D : ℚ) (P : Program n) (x : State n) : State n :=
  let s := fetch x.s
  let w := fetch x.w
  let p := P s w
  let e := save p.1
  let g := save p.2
  ⟨Vector.ofFn (nextScale b ε D s w e),Vector.ofFn (nextWeight b ε D s w e g),
    x.total + value b s w e g⟩

def run (b ε D : ℚ) (P : Program n) (k : ℕ) :=
  settle (step b ε D P) k (start n ε)

def solve (b ε D : ℚ) (P : Program n) :=
  let j := rounds n ε D
  (run b ε D P j).total / j

variable (b ε D : ℚ) (P : Program n)

def S (k : ℕ) := fetch (run b ε D P k).s
def W (k : ℕ) := fetch (run b ε D P k).w
def E (k : ℕ) := (P (S b ε D P k) (W b ε D P k)).1
def G (k : ℕ) := (P (S b ε D P k) (W b ε D P k)).2

theorem succ (k : ℕ) : run b ε D P (k+1) = step b ε D P (run b ε D P k) := by
  rw [run,run,settle_eq,settle_eq,Function.iterate_succ_apply']

theorem scale_eq (k : ℕ) :
    S b ε D P (k+1) = nextScale b ε D (S b ε D P k) (W b ε D P k) (E b ε D P k) := by
  simp only [S,W,E,succ,step,fetch_ofFn,save_eq]

theorem weight_eq (k : ℕ) :
    W b ε D P (k+1) = nextWeight b ε D (S b ε D P k) (W b ε D P k)
      (E b ε D P k) (G b ε D P k) := by
  simp only [S,W,E,G,succ,step,fetch_ofFn,save_eq]

theorem sum_eq (k : ℕ) :
    (run b ε D P k).total =
      ∑ i ∈ Finset.range k, value b (S b ε D P i) (W b ε D P i) (E b ε D P i) (G b ε D P i) := by
  induction k with
  | zero => rw [Finset.range_zero,Finset.sum_empty];rfl
  | succ k ih =>
    rw [Finset.sum_range_succ,← ih,succ]
    simp only [step,save_eq]
    rfl

theorem result :
    (solve b ε D P : ℝ) = returned (Regret.rounds n ε D) b (real ∘ S b ε D P) (real ∘ W b ε D P)
      (real ∘ E b ε D P) (real ∘ G b ε D P) := by
  simp only [solve,sum_eq,returned,Rat.cast_div,Rat.cast_sum,Rat.cast_natCast,cast_value,
    cast_rounds,Function.comp_apply]

end RegularCapacity.RationalGame
end

/-!
# Correctness for any pair of linear programs meeting the row and column specifications
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.RationalGame

open MeasureTheory Filter Topology Set
open Exact (V real real_apply save save_eq)
variable {n k j m : ℕ} {v w : V n} {b ε D : ℚ}
open Exact (Block fetch fetch_ofFn settle settle_eq)
open ScaleGame
variable {s e g : V n}

open Mesh GridGame Regret
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Ladder n (Lp ℝ 2 μ)} {t : ℕ → ℝ} {Z : Lp ℝ 2 μ} {L δ : ℝ}
  {T : Set (Fin n → ℝ)} {P : Program n}

theorem run_ok (hn : 0 < n) (hd : (ε:ℝ) ≤ D) (b : ℚ) (P : Program n) (j : ℕ) :
    Run j b ε D (real ∘ S b ε D P) (real ∘ W b ε D P) (real ∘ E b ε D P) (real ∘ G b ε D P) := by
  refine ⟨?_,?_,fun k _ => ?_,fun k _ => ?_⟩
  · intro i
    simp only [Function.comp_apply,S,run,settle,start,fetch_ofFn,real_apply]
    exact ⟨le_rfl,hd⟩
  · have h : 0 < (n:ℝ) := by exact_mod_cast hn
    simp only [Function.comp_apply,W,run,settle,start,fetch_ofFn,simplex,mem_ofPred_eq,real_apply,
      Rat.cast_div,Rat.cast_one,Rat.cast_natCast]
    refine ⟨fun _ => by positivity,?_⟩
    simp [h.ne']
  · simp only [Function.comp_apply,scale_eq,cast_scale]
  · simp only [Function.comp_apply,weight_eq,cast_weight]

def Correct (t : ℕ → ℝ) (T : Set (Fin n → ℝ)) (ε D : ℝ) (P : Program n) :=
  ∀ s w, real s ∈ scales n ε D → real w ∈ simplex n →
    Programs t T ε (real s) (real w) (real (P s w).1) (real (P s w).2)

theorem sound (ht : Times n t) (he : (ε:ℝ) ∈ Ioc (0:ℝ) 1)
    (hb : (b:ℝ) ∈ Icc (0:ℝ) 2) (hL : 0 ≤ L) (hz : ‖Z‖ ≤ 3) (hD : (D:ℝ) = L+3)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ (ε:ℝ)^4/(16*(4*n+3)*(L+3)^3))
    (hT : Controlled F Z L (L+3) δ T) (hc : Correct t T ε D P) :
    |(solve b ε D P : ℝ) - Truncated.Θ F t Z b L| ≤ 7*(ε:ℝ) := by
  have hD' : 1 ≤ L+3 := by linarith
  have hs := run_ok ht.positive (he.2.trans (hD'.trans_eq hD.symm)) b P
    (Regret.rounds n (ε:ℝ) (L+3))
  rw [hD] at hs
  rw [result,hD]
  refine precise ht he hb hL hz hδ hδ' hT hs ?_
  intro k hk
  obtain ⟨hx,hw⟩ := valid (setting he hD') ht.positive hs hk.le
  exact hc _ _ (by rw [hD];exact hx) hw

end RegularCapacity.RationalGame
end
