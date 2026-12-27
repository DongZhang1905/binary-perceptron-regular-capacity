import RegularCapacity.FlowMatrix.Column

/-!
# Equivalence of the rational matrix programs with the two finite optimization problems
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.FlowMatrix

open MeasureTheory Filter Topology Set
open Polytope Polytope.Form FlowLP
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Catalog ι] [Catalog κ] {n : ℕ} {v : ι → ℚ} {a p : κ → ℚ} {x₀ : ι}
  {e : ℚ} {t : ℕ → ℚ} {r : ℕ}
variable [MeasurableSpace κ] {D : ℝ → κ} {z : Var n ι κ → ℝ}
  {P : ℕ → ι → ℝ} {W : Fin n → Table ι κ}
variable [MeasurableSingletonClass κ] [MeasurableSpace ι] [StandardBorelSpace ι]
  {δ : ℚ}
open Exact (real real_apply)
variable {C s w : Fin n → ℚ} {Z : Var n ι κ → ℚ}

theorem column_bundle (hm : Measurable D) (hd : ∀ b, mass Smoothing.normal D b = (p b:ℝ))
    (h : Column D (fun x => (v x:ℝ)) x₀ (δ:ℝ) (fun i => (t i:ℝ)) P W) :
    Meets (columns v p x₀ δ t) (bundle P W) := by
  rw [columns_iff hd]
  refine ⟨⟨truncate h.feasible,?_,?_,?_⟩,bounded hm h.feasible⟩
  · rw [states_bundle _ _ le_rfl]
    exact h.centered
  · rw [states_bundle _ _ le_rfl]
    exact h.signs
  intro i hi
  rw [states_bundle _ _ hi]
  exact h.early i hi

theorem row_bundle (hm : Measurable D) (hd : ∀ b, mass Smoothing.normal D b = (p b:ℝ))
    (h : Feasible D (fun x => (v x:ℝ)) x₀ (2*δ) 1 P W) :
    Meets (rows v p x₀ δ) (bundle P W) :=
  (rows_iff hd).mpr ⟨truncate h,bounded hm h⟩

theorem best (hm : Measurable D) (hd : ∀ b, mass Smoothing.normal D b = (p b:ℝ))
    (ho : Opt (columns v p x₀ δ t) (maximize v a w) Z) :
    Best D (fun x => (v x:ℝ)) (fun b => (a b:ℝ)) x₀ (δ:ℝ)
      (fun i => (t i:ℝ)) (real w) (states (lift Z)) (triples (lift Z)) := by
  refine ⟨((columns_iff hd).mp ho.feasible).1,?_⟩
  intro P' W' h
  have he := ho.minimum _ (column_bundle hm hd h)
  rw [run_eq,maximize_eq,maximize_eq,neg_le_neg_iff,triples_bundle] at he
  exact he

theorem attainable (hm : Measurable D) (hd : ∀ b, mass Smoothing.normal D b = (p b:ℝ))
    (E : Fin n → ℝ) :
    E ∈ RowLP.errors D (fun x => (v x:ℝ)) (fun b => (a b:ℝ)) x₀ (δ:ℝ) (real C) ↔
      ∃ z, Meets (rows v p x₀ δ) z ∧ E =
        RowLP.residual (fun x => (v x:ℝ)) (fun b => (a b:ℝ)) (real C) (triples z) := by
  constructor
  · rintro ⟨P,W,h,rfl⟩
    exact ⟨bundle P W,row_bundle hm hd h,rfl⟩
  rintro ⟨z,h,rfl⟩
  exact ⟨_,_,((rows_iff hd).mp h).1,rfl⟩

theorem optimum (hm : Measurable D) (hd : ∀ b, mass Smoothing.normal D b = (p b:ℝ))
    (ho : Opt (rows v p x₀ δ) (minimize v a C s w) Z) :
    let T := RowLP.errors D (fun x => (v x:ℝ)) (fun b => (a b:ℝ)) x₀ (δ:ℝ) (real C)
    let E := real (recoverR v a C Z)
    E ∈ T ∧ ∀ E' ∈ T, ScaleGame.weights (real s) (real w) ⬝ᵥ E ≤
      ScaleGame.weights (real s) (real w) ⬝ᵥ E' := by
  dsimp only
  rw [recoverR_eq]
  refine ⟨(attainable hm hd _).mpr ⟨lift Z,ho.feasible,rfl⟩,?_⟩
  intro E hE
  obtain ⟨z,hz,rfl⟩ := (attainable hm hd _).mp hE
  have he := ho.minimum z hz
  rw [run_eq,minimize_eq,minimize_eq] at he
  exact he

end RegularCapacity.FlowMatrix
end

/-!
# Running a linear optimizer on the two explicit finite systems
-/
set_option autoImplicit false
section
namespace RegularCapacity.FlowMatrix

open MeasureTheory Filter Topology Set
open Polytope Polytope.Form FlowLP
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Catalog ι] [Catalog κ] {n : ℕ} {v : ι → ℚ} {a p : κ → ℚ} {x₀ : ι}
  {e : ℚ} {t : ℕ → ℚ} {r : ℕ}
variable [MeasurableSpace κ] {D : ℝ → κ} {z : Var n ι κ → ℝ}
  {P : ℕ → ι → ℝ} {W : Fin n → Table ι κ}
variable [MeasurableSingletonClass κ] [MeasurableSpace ι] [StandardBorelSpace ι]
  {δ : ℚ}
open Exact (real real_apply)
variable {C s w : Fin n → ℚ} {Z : Var n ι κ → ℚ}
open GridObservation Mesh GridGame
variable {L : ℝ} {R : ℝ → ι}

abbrev Solver :=
  {α : Type} → [Fintype α] → [DecidableEq α] → [Catalog α] →
    Constraints α → Form α → α → ℚ

def Sound (A : Solver) := ∀ {α : Type} [Fintype α] [DecidableEq α] [Catalog α],
  Optimizes (α := α) A

variable {A : Solver}

theorem Sound.result (hA : Sound A) {α : Type} [Fintype α] [DecidableEq α] [Catalog α]
    {H : Constraints α} (c : Form α) (hf : ∃ x, Meets H x)
    (hb : ∀ x, Meets H x → Meets (cube α) x) : Opt H c (A H c) := by
  obtain ⟨x,hx⟩ := hf
  have ho := hA H c ⟨x,meets_append.mpr ⟨hx,hb _ hx⟩⟩
  exact ⟨(meets_append.mp ho.feasible).1,fun y hy =>
    ho.minimum y (meets_append.mpr ⟨hy,hb y hy⟩)⟩

def col (A : Solver) (v : ι → ℚ) (a p : κ → ℚ) (x₀ : ι) (δ : ℚ)
    (t : ℕ → ℚ) (w : Fin n → ℚ) : Fin n → ℚ :=
  recoverC v a (A (columns v p x₀ δ t) (maximize v a w))

def loss (A : Solver) (v : ι → ℚ) (a p : κ → ℚ) (x₀ : ι) (δ : ℚ)
    (C s w : Fin n → ℚ) : Fin n → ℚ :=
  recoverR v a C (A (rows v p x₀ δ) (minimize v a C s w))

theorem solveC (hA : Sound A) (hd : Quant D (fun b => (a b:ℝ)) (δ:ℝ))
    (hp : ∀ b, mass Smoothing.normal D b = (p b:ℝ))
    (hv : Signed (fun x => (v x:ℝ)) x₀ R (δ:ℝ))
    (ht : Times n (fun i => (t i:ℝ))) (hw : real w ∈ simplex n)
    {θ ε : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1)
    (hg : ∀ i < n, (4*n+3)*(δ:ℝ) ≤ θ*(1-(t i:ℝ)))
    (h₁ : (2*n+1)*(δ:ℝ)+θ ≤ ε) (h₂ : 2*(δ:ℝ) ≤ ε) (he : ε ≤ 1) :
    ScaleGame.Column (fun i => (t i:ℝ)) ε (real w) (real (col A v a p x₀ δ t w)) ∧
      ∀ i, |real (col A v a p x₀ δ t w) i| ≤ 2 := by
  obtain ⟨g,hg',_⟩ := GridGame.realizes ht (real w)
  obtain ⟨P,W,h,_⟩ := columns_forward hd hv hg'
  have ho := hA.result (maximize v a w) ⟨bundle P W,column_bundle hd.meas hp h⟩
    (fun _ hh => (meets_append.mp hh).2)
  rw [col,recoverC_eq]
  exact (best hd.meas hp ho).result ht hd hv hw hθ hg h₁ h₂ he

theorem solveR (hA : Sound A) (hd : Quant D (fun b => (a b:ℝ)) (δ:ℝ))
    (hp : ∀ b, mass Smoothing.normal D b = (p b:ℝ))
    (hv : Net (fun x => (v x:ℝ)) x₀ R (δ:ℝ) (Icc 0 L)) (hL : 0 ≤ L)
    {u : ℕ → ℝ} (ht : Times n u) (hs : Strict n u) (hc : RowLP.Coeff u (real C) (δ:ℝ))
    (s w : Fin n → ℚ) :
    let T := RowLP.errors D (fun x => (v x:ℝ)) (fun b => (a b:ℝ)) x₀ (δ:ℝ) (real C)
    let E := real (loss A v a p x₀ δ C s w)
    E ∈ T ∧ ∀ E' ∈ T, ScaleGame.weights (real s) (real w) ⬝ᵥ E ≤
      ScaleGame.weights (real s) (real w) ⬝ᵥ E' := by
  obtain ⟨E,hE,_⟩ := RowLP.forward hd hv ht.positive ht hs hc (Truncated.box_zero _ hL) hL
  obtain ⟨z,hz,_⟩ := (attainable hd.meas hp E).mp hE
  have ho := hA.result (minimize v a C s w) ⟨z,hz⟩ (fun _ hh => (meets_append.mp hh).2)
  exact optimum hd.meas hp ho

end RegularCapacity.FlowMatrix
end
