import RegularCapacity.FlowMatrix.Vars
import RegularCapacity.Lattice.Points

/-!
# The column constraints and both linear objectives
-/
set_option autoImplicit false
section
namespace RegularCapacity.FlowMatrix

open MeasureTheory Filter Topology Set
open Polytope Polytope.Form FlowLP
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Catalog ι] [Catalog κ] {n : ℕ} {v : ι → ℚ} {a p : κ → ℚ} {x₀ : ι}
  {e : ℚ} {t : ℕ → ℚ} {r : ℕ}
variable {D : ℝ → κ} {z : Var n ι κ → ℝ}
  {P : ℕ → ι → ℝ} {W : Fin n → Table ι κ}

def center (v : ι → ℚ) : Rule n ι κ :=
  equal (total fun x => times (v x) (node n x)) (lit 0)

def signed (v : ι → ℚ) : Rule n ι κ :=
  pack fun x => if |v x| = 1 then [] else below (node n x) (lit 0)

def variance (v : ι → ℚ) (δ : ℚ) (t : ℕ → ℚ) : Rule n ι κ :=
  pack fun j : Fin (n+1) => below (lit (t j.val - 3*δ))
    (total fun x => times (v x ^ 2) (node j.val x))

def columns (v : ι → ℚ) (p : κ → ℚ) (x₀ : ι) (δ : ℚ) (t : ℕ → ℚ) : Rule n ι κ :=
  (transition v p x₀ (2*δ) 0 ++ center v ++ signed v ++ variance v δ t) ++ cube _

def rows (v : ι → ℚ) (p : κ → ℚ) (x₀ : ι) (δ : ℚ) : Rule n ι κ :=
  transition v p x₀ (2*δ) 1 ++ cube _

def mean (l : Fin n) (f : ι → κ → ι → ℚ) : Entry n ι κ :=
  total fun x => total fun b => total fun y => times (f x b y) (edge l x b y)

def revenue (v : ι → ℚ) (a : κ → ℚ) (l : Fin n) : Entry n ι κ :=
  mean l (fun _ b y => a b * v y)

def error (v : ι → ℚ) (a : κ → ℚ) (C : Fin n → ℚ) (l : Fin n) : Entry n ι κ :=
  mean l (fun x b y => (v y - v x - C l*a b)^2)

def cost (w : Fin n → ℚ) (f : Fin n → Entry n ι κ) :=
  total fun l => times (w l) (f l)

def maximize (v : ι → ℚ) (a : κ → ℚ) (w : Fin n → ℚ) : Entry n ι κ :=
  times (-1) (cost w (revenue v a))

def minimize (v : ι → ℚ) (a : κ → ℚ) (C s w : Fin n → ℚ) : Entry n ι κ :=
  cost (fun i => w i/(2*s i)) (error v a C)

variable {δ : ℚ} {C s w : Fin n → ℚ}

omit [Catalog ι] [Catalog κ] in
theorem center_iff : Meets (center v) z ↔ ∑ x, states z n x * (v x:ℝ) = 0 := by
  simp [center,mul_comm]

omit [Catalog κ] in
theorem signed_iff :
    Meets (signed v) z ↔ ∀ x, 0 < states z n x → |(v x:ℝ)| = 1 := by
  rw [signed,meets_pack]
  apply forall_congr'
  intro x
  have h : |(v x:ℝ)| = 1 ↔ |v x| = 1 := by norm_cast
  by_cases hx : |v x| = 1
  · simp [hx,h,Meets]
  simp [hx,h]

omit [Catalog κ] [Catalog ι] in
theorem variance_iff : Meets (variance v δ t) z ↔ ∀ i ≤ n, (t i:ℝ)-3*δ ≤
    FlowLP.variance (fun x => (v x:ℝ)) (states z i) := by
  simp only [variance,meets_pack,meets_below,ev_total,ev_times,ev_lit,ev_node,
    Rat.cast_sub,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat,FlowLP.variance,mul_comm (states z _ _)]
  exact ⟨fun h i hi => h ⟨i,Nat.lt_succ_of_le hi⟩,fun h i => h i.val (Nat.le_of_lt_succ i.isLt)⟩

theorem columns_iff (hd : ∀ b, mass Smoothing.normal D b = (p b:ℝ)) :
    Meets (columns v p x₀ δ t) z ↔
      Column D (fun x => (v x:ℝ)) x₀ (δ:ℝ) (fun i => (t i:ℝ)) (states z) (triples z) ∧
        Meets (cube _) z := by
  simp only [columns,meets_append,center_iff,signed_iff,variance_iff]
  constructor
  · rintro ⟨⟨⟨⟨h,hc⟩,hs⟩,hv⟩,hb⟩
    exact ⟨⟨by simpa using (transition_iff hd hb).mp h,hc,hs,hv⟩,hb⟩
  rintro ⟨h,hb⟩
  exact ⟨⟨⟨⟨(transition_iff hd hb).mpr (by simpa using h.feasible),h.centered⟩,
    h.signs⟩,h.early⟩,hb⟩

theorem rows_iff (hd : ∀ b, mass Smoothing.normal D b = (p b:ℝ)) :
    Meets (rows v p x₀ δ) z ↔
      Feasible D (fun x => (v x:ℝ)) x₀ (2*δ) 1 (states z) (triples z) ∧
        Meets (cube _) z := by
  rw [rows,meets_append,and_congr_left_iff]
  intro hb
  rw [transition_iff hd hb,Rat.cast_mul,Rat.cast_ofNat]

end RegularCapacity.FlowMatrix
end

/-!
# Decoding optimal values into the two vectors used by the outer iteration
-/
set_option autoImplicit false
section
namespace RegularCapacity.FlowMatrix

open MeasureTheory Filter Topology Set
open Polytope Polytope.Form FlowLP
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {n : ℕ} {v : ι → ℚ} {a p : κ → ℚ} {x₀ : ι}
  {e : ℚ} {t : ℕ → ℚ} {r : ℕ}
variable {D : ℝ → κ} {z : Var n ι κ → ℝ}
  {P : ℕ → ι → ℝ} {W : Fin n → Table ι κ}
open Exact (real real_apply)
variable {δ : ℚ} {C s w : Fin n → ℚ} {Z : Var n ι κ → ℚ}

noncomputable def lift (z : Var n ι κ → ℚ) (u : Var n ι κ) : ℝ := z u

def recoverC (v : ι → ℚ) (a : κ → ℚ) (Z : Var n ι κ → ℚ) (i : Fin n) :=
  max ((revenue v a i).run Z) 0

def recoverR (v : ι → ℚ) (a : κ → ℚ) (C : Fin n → ℚ)
    (Z : Var n ι κ → ℚ) (i : Fin n) := (error v a C i).run Z

theorem mean_eq (l : Fin n) (f : ι → κ → ι → ℚ) :
    ev z (mean l f) = pay (triples z l) (fun x b y => (f x b y:ℝ)) := by
  simp [mean,pay,mul_comm]

theorem revenue_eq (l : Fin n) :
    ev z (revenue v a l) =
      costs (fun x => (v x:ℝ)) (fun b => (a b:ℝ)) (triples z) l := by
  simp [revenue,mean_eq,costs,payoff]

theorem error_eq (l : Fin n) :
    ev z (error v a C l) =
      RowLP.residual (fun x => (v x:ℝ)) (fun b => (a b:ℝ)) (real C) (triples z) l := by
  simp [error,mean_eq,RowLP.residual,real_apply]

theorem recoverC_eq :
    real (recoverC v a Z) =
      clipped (fun x => (v x:ℝ)) (fun b => (a b:ℝ)) (triples (lift Z)) := by
  ext i
  simp [real_apply,recoverC,revenue_eq,clipped,costs]
  rfl

theorem recoverR_eq :
    real (recoverR v a C Z) =
      RowLP.residual (fun x => (v x:ℝ)) (fun b => (a b:ℝ)) (real C) (triples (lift Z)) := by
  ext i
  rw [real_apply,recoverR,run_eq,error_eq]
  rfl

theorem maximize_eq :
    ev z (maximize v a w) =
      -(real w ⬝ᵥ costs (fun x => (v x:ℝ)) (fun b => (a b:ℝ)) (triples z)) := by
  simp [maximize,cost,revenue_eq,dotProduct,real_apply]

theorem minimize_eq :
    ev z (minimize v a C s w) = ScaleGame.weights (real s) (real w) ⬝ᵥ
      RowLP.residual (fun x => (v x:ℝ)) (fun b => (a b:ℝ)) (real C) (triples z) := by
  simp [minimize,cost,error_eq,dotProduct,ScaleGame.weights,real_apply]

end RegularCapacity.FlowMatrix
end
