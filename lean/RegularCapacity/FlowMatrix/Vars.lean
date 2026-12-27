import RegularCapacity.Lattice.Points
import RegularCapacity.Polytope.Forms
import RegularCapacity.RowLP.Forward

/-!
# Finite coordinates for state probabilities and transition masses
-/
set_option autoImplicit false
section
namespace RegularCapacity.FlowMatrix

open MeasureTheory Filter Topology Set
open Polytope Polytope.Form FlowLP
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Catalog ι] [Catalog κ] {n : ℕ} {v : ι → ℚ} {a p : κ → ℚ} {x₀ : ι}
  {e : ℚ} {t : ℕ → ℚ} {r : ℕ}

abbrev Var (n : ℕ) (ι κ : Type) := (Fin (n+1) × ι) ⊕ (Fin n × ι × κ × ι)
abbrev Rule (n : ℕ) (ι κ : Type) := Constraints (Var n ι κ)
abbrev Entry (n : ℕ) (ι κ : Type) := Form (Var n ι κ)

def hub (i : ℕ) : Fin (n+1) := ⟨min i n,Nat.lt_succ_of_le (min_le_right _ _)⟩

def node (i : ℕ) (x : ι) : Entry n ι κ :=
  coord (.inl (hub i,x))

def edge (l : Fin n) (x : ι) (b : κ) (y : ι) : Entry n ι κ :=
  coord (.inr (l,x,b,y))

def states {K : Type} (z : Var n ι κ → K) (i : ℕ) (x : ι) := z (.inl (hub i,x))
def triples {K : Type} (z : Var n ι κ → K) (l : Fin n) (x : ι) (b : κ) (y : ι) :=
  z (.inr (l,x,b,y))

def bundle {K : Type} (P : ℕ → ι → K) (W : Fin n → ι → κ → ι → K) :
    Var n ι κ → K
  | .inl (j,x) => P j.val x
  | .inr (l,x,b,y) => W l x b y

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Catalog ι] [Catalog κ] in
theorem states_bundle {K : Type} (P : ℕ → ι → K) (W : Fin n → ι → κ → ι → K)
    {i : ℕ} (hi : i ≤ n) : states (bundle P W) i = P i := by
  ext x
  simp [states,hub,bundle,min_eq_left hi]

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Catalog ι] [Catalog κ] in
theorem triples_bundle {K : Type} (P : ℕ → ι → K) (W : Fin n → ι → κ → ι → K) :
    triples (bundle P W) = W := rfl

variable {z : Var n ι κ → ℝ}

omit [Catalog ι] [Catalog κ] in
@[simp] theorem ev_node (i : ℕ) (x : ι) : ev z (node i x) = states z i x :=
  ev_coord z _

omit [Catalog ι] [Catalog κ] in
@[simp] theorem ev_edge (l : Fin n) (x : ι) (b : κ) (y : ι) :
    ev z (edge l x b y) = triples z l x b y :=
  ev_coord z _

theorem size (n : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] :
    Fintype.card (Var n ι κ) =
      (n+1)*Fintype.card ι + n*(Fintype.card ι*(Fintype.card κ*Fintype.card ι)) := by
  simp [Var]

end RegularCapacity.FlowMatrix
end

/-!
# Encoding fresh input, conservation of mass and both signs of the drift bound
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

def start (x₀ : ι) : Rule n ι κ :=
  pack fun x => equal (node 0 x) (lit (if x₀ = x then 1 else 0))

def inflow (p : κ → ℚ) (l : Fin n) : Rule n ι κ :=
  pack fun x => pack fun b => equal (total fun y => edge l x b y) (times (p b) (node l.val x))

def outflow (l : Fin n) : Rule n ι κ :=
  pack fun y => equal (total fun x => total fun b => edge l x b y) (node (l.val+1) y)

def drift (v : ι → ℚ) (e : ℚ) (l : Fin n) : Rule n ι κ :=
  pack fun x =>
    let F := total fun b => total fun y => times (v y-v x) (edge l x b y)
    below F (times e (node l.val x)) ++ below (times (-e) (node l.val x)) F

def transition (v : ι → ℚ) (p : κ → ℚ) (x₀ : ι) (e : ℚ) (r : ℕ) : Rule n ι κ :=
  start x₀ ++ pack fun l : Fin n =>
    inflow p l ++ outflow l ++ if r ≤ l.val then drift v e l else []

theorem inflow_iff (hd : ∀ b, mass Smoothing.normal D b = (p b:ℝ)) (l : Fin n) :
    Meets (inflow p l) z ↔
      ∀ x b, ∑ y, triples z l x b y = states z l.val x * mass Smoothing.normal D b := by
  simp only [inflow,meets_pack,meets_equal,ev_total,ev_edge,ev_times,ev_node,hd,mul_comm]

omit [Catalog κ] in
theorem outflow_iff (l : Fin n) :
    Meets (outflow l) z ↔
      ∀ y, ∑ x, ∑ b, triples z l x b y = states z (l.val+1) y := by simp [outflow]

omit [Catalog κ] in
theorem drift_iff (l : Fin n) :
    Meets (drift v e l) z ↔ Drift (fun x => (v x:ℝ)) (states z l.val) (triples z l) (e:ℝ) := by
  simp only [drift,meets_pack,meets_append,meets_below,ev_total,ev_times,
    ev_edge,ev_node,Drift,abs_le,Rat.cast_sub,Rat.cast_neg,neg_mul]
  simp only [mul_comm (triples z _ _ _ _),and_comm]

theorem transition_iff (hd : ∀ b, mass Smoothing.normal D b = (p b:ℝ))
    (hb : Meets (cube (Var n ι κ)) z) :
    Meets (transition v p x₀ e r) z ↔
      Feasible D (fun x => (v x:ℝ)) x₀ (e:ℝ) r (states z) (triples z) := by
  have hi (l : Fin n) : Meets (if r ≤ l.val then drift v e l else []) z ↔
      (r ≤ l.val → Drift (fun x => (v x:ℝ)) (states z l.val) (triples z l) (e:ℝ)) := by
    by_cases h : r ≤ l.val
    · simp [h,drift_iff]
    simp [h,Meets]
  simp only [transition,meets_append,meets_pack,start,meets_equal,ev_node,ev_lit,
    apply_ite (Rat.cast : ℚ → ℝ),Rat.cast_zero,Rat.cast_one,inflow_iff hd,outflow_iff,hi]
  exact ⟨fun h => ⟨h.1,fun l => ⟨fun x b y =>
    (meets_cube.mp hb (.inr (l,x,b,y))).1,(h.2 l).1.1,(h.2 l).1.2⟩,
    fun l => (h.2 l).2⟩,fun h =>
      ⟨h.start,fun l => ⟨⟨(h.cell l).source,(h.cell l).target⟩,h.drift l⟩⟩⟩

end RegularCapacity.FlowMatrix
end

/-!
# The cube bounds are redundant on feasible transition flows
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.FlowMatrix

open MeasureTheory Filter Topology Set
open Polytope Polytope.Form FlowLP
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Catalog ι] [Catalog κ] {n : ℕ} {v : ι → ℚ} {a p : κ → ℚ} {x₀ : ι}
  {e : ℚ} {t : ℕ → ℚ} {r : ℕ}
variable {D : ℝ → κ} {z : Var n ι κ → ℝ}
  {P : ℕ → ι → ℝ} {W : Fin n → Table ι κ}


omit [Catalog ι] [Catalog κ] [DecidableEq κ] in
theorem truncate {v : ι → ℝ} {e : ℝ} (h : Feasible D v x₀ e r P W) :
    Feasible D v x₀ e r (states (bundle P W)) (triples (bundle P W)) := by
  refine ⟨?_,fun i => ?_,fun i hi => ?_⟩
  · rw [states_bundle _ _ (Nat.zero_le _)]
    exact h.start
  · rw [triples_bundle,states_bundle _ _ i.isLt,states_bundle _ _ i.isLt.le]
    exact h.cell i
  rw [triples_bundle,states_bundle _ _ i.isLt.le]
  exact h.drift i hi

variable [MeasurableSpace κ] [MeasurableSingletonClass κ] [MeasurableSpace ι] [StandardBorelSpace ι]

theorem bounded {v : ι → ℝ} {e : ℝ} (hm : Measurable D) (h : Feasible D v x₀ e r P W) :
    Meets (cube (Var n ι κ)) (bundle P W) := by
  obtain ⟨S,hS⟩ := h.simulate hm
  apply meets_cube.mpr
  rintro (⟨i,x⟩|⟨l,x,b,y⟩)
  · rw [bundle,← hS.law i.val (Nat.le_of_lt_succ i.isLt)]
    exact ⟨measureReal_nonneg,measureReal_le_one⟩
  rw [bundle,← hS.cell]
  exact ⟨measureReal_nonneg,measureReal_le_one⟩

theorem bundle_valid (hm : Measurable D) (hd : ∀ b, mass Smoothing.normal D b = (p b:ℝ))
    (h : Feasible D (fun x => (v x:ℝ)) x₀ (e:ℝ) r P W) :
    Meets (transition v p x₀ e r ++ cube (Var n ι κ)) (bundle P W) :=
  meets_append.mpr ⟨(transition_iff hd (bounded hm h)).mpr (truncate h),bounded hm h⟩

end RegularCapacity.FlowMatrix
end
