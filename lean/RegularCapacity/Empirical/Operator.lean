import RegularCapacity.Empirical.Metric
import RegularCapacity.Gaussian.OperatorTail

/-!
# An operator bound at every stage of the reverse design
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Empirical

open MeasureTheory Filter Topology Set
open ProbabilityTheory Spectral Sampling Obstruction Replacement
open Smoothing (normal)
open scoped Real
variable {k : ℕ} {a b δ : ℝ} {U V : Fin k → Input k → ℝ} {c : Vec k}
  {f g : Input k → ℝ}

theorem entries {p q : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {G : Ω → Rect p q}
    (h : MeasurePreserving G μ (matrixLaw p q)) :
    Gaussian.Standard μ (fun i : Fin p × Fin q => fun ω => G ω i.1 i.2) := by
  have hm := (flattened p q).comp h
  have hi (i : Fin p × Fin q) :
      MeasurePreserving (fun ω => G ω i.1 i.2) μ normal :=
    (measurePreserving_eval _ i).comp hm
  refine ⟨fun i => (hi i).hasLaw,?_⟩
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (hi i).measurable.aemeasurable)]
  simp only [(hi _).map_eq]
  exact hm.map_eq

theorem subentries {p q : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {G : Ω → Rect p q} {N : ℝ} (hN : 0 < N)
    (h : MeasurePreserving G μ (matrixLaw p q)) :
    Gaussian.SubEntries μ (fun ω => scaled N (G ω)) N 1 := by
  constructor
  · simp only [scaled,Matrix.smul_apply,Matrix.of_apply,smul_eq_mul,
      mul_inv_cancel_left₀ (Real.sqrt_pos.mpr hN).ne']
    exact (entries h).indep
  intro i j
  simp only [scaled,Matrix.smul_apply,Matrix.of_apply,smul_eq_mul,
    mul_inv_cancel_left₀ (Real.sqrt_pos.mpr hN).ne']
  exact (entries h).subgaussian (i,j)

def matrix (a : ℝ) (U V : Fin k → Input k → ℝ) (i : ℕ) : Matrices (@m k) (@n k) :=
  fun w => design a U V i w.2

def level (a : ℝ) := Gaussian.level (|a|+1) 1 1

theorem level_nonneg (a : ℝ) : 0 ≤ level a := sq_nonneg _

theorem operator {i : ℕ} (hu : Rows a b δ c U) (hv : Cols δ c V) (hi : i ≤ k) :
    ∀ᶠ w in atLoad k a, Bound (scaled (size w) (matrix a U V i w)) (level a) := by
  apply high_iff.mpr
  have hn : Tendsto (fun d : ℕ × ℕ => (d.2:ℝ)) (regime a) atTop :=
    tendsto_natCast_atTop_atTop.comp (n_top a)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((Gaussian.tail_limit zero_lt_one).comp hn) (Eventually.of_forall fun _ => risk_nonneg) ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0),
    (aspect a).eventually_le_const (show a < |a|+1 by linarith [le_abs_self a])] with d hd he
  have h := subentries hd (design_law hu hv d.1 d.2 hi)
  refine h.operator hd (show 0 < |a|+1 by positivity) zero_lt_one zero_lt_one ?_ ?_ le_rfl
  · rw [Fintype.card_fin]; exact (div_le_iff₀ hd).mp he
  rw [Fintype.card_fin]
  exact le_mul_of_one_le_left hd.le (le_add_of_nonneg_left (abs_nonneg _))

theorem limited {i : ℕ} (hu : Rows a b δ c U) (hv : Cols δ c V) (hi : i ≤ k) :
    Limited a (matrix a U V i) :=
  ⟨level a,level_nonneg a,operator hu hv hi⟩

end RegularCapacity.Empirical
end

/-!
# The two empirical Gram matrices converge to identity
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Empirical

open MeasureTheory Filter Topology Set
open ProbabilityTheory Spectral Sampling Obstruction Replacement
open Smoothing (normal)
open scoped Real
variable {k : ℕ} {a b δ : ℝ} {U V : Fin k → Input k → ℝ} {c : Vec k}
  {f g : Input k → ℝ}

def rowSample (f : Input k → ℝ) : Family (@m k) := fun w => coord f (rowDeck w.2)
def colSample (f : Input k → ℝ) : Family (@n k) := fun w => coord f (colDeck w.2)

def rowDir (a : ℝ) (U : Fin k → Input k → ℝ) (l : Fin k) : Family (@m k) :=
  (√a)⁻¹ • rowSample (U l)
def colDir (V : Fin k → Input k → ℝ) (l : Fin k) : Family (@n k) := colSample (V l)
def R (l : Fin k) := rowSample (shock l)
def C (l : Fin k) := colSample (shock l)

theorem row_dot (ha : 0 < a) (hf : Measurable f) (hg : Measurable g)
    (hx : MemLp f 2 (iid k)) (hy : MemLp g 2 (iid k)) :
    Dot a (rowSample f) (rowSample g) (a * ∫ s, f s*g s ∂iid k) := by
  unfold Dot
  exact row_mean (f := fun s => f s*g s) ha (hf.mul hg) (hx.integrable_mul hy)

theorem col_dot (a : ℝ) (hf : Measurable f) (hg : Measurable g)
    (hx : MemLp f 2 (iid k)) (hy : MemLp g 2 (iid k)) :
    Dot a (colSample f) (colSample g) (∫ s, f s*g s ∂iid k) := by
  unfold Dot
  exact col_mean (f := fun s => f s*g s) a (hf.mul hg) (hx.integrable_mul hy)

theorem row_gram (ha : 0 < a) (hu : Rows a b δ c U) (l j : Fin k) :
    Dot a (rowDir a U l) (rowDir a U j) (if l = j then 1 else 0) := by
  have h := row_dot ha (hu.measurable l) (hu.measurable j) (hu.square l) (hu.square j)
  have he := (((h.smul (√a)⁻¹).symm).smul (√a)⁻¹).symm
  rw [hu.gram,← mul_assoc,← sq,inv_pow,Real.sq_sqrt ha.le,inv_mul_cancel_left₀ ha.ne'] at he
  exact he

theorem col_gram (a : ℝ) (hv : Cols δ c V) (l j : Fin k) :
    Dot a (colDir V l) (colDir V j) (if l = j then 1 else 0) := by
  have h := col_dot a (hv.measurable l) (hv.measurable j) (hv.square l) (hv.square j)
  rw [hv.gram] at h
  exact h

theorem row_diag (ha : 0 < a) (hu : Rows a b δ c U) (l : Fin k) :
    Dot a (rowDir a U l) (rowDir a U l) 1 := by simpa using row_gram ha hu l l

theorem col_diag (a : ℝ) (hv : Cols δ c V) (l : Fin k) :
    Dot a (colDir V l) (colDir V l) 1 := by simpa using col_gram a hv l l

end RegularCapacity.Empirical
end

/-!
# Off-diagonal centering and the two mixed moment formulas
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Empirical

open MeasureTheory Filter Topology Set
open ProbabilityTheory Spectral Sampling Obstruction Replacement
open Smoothing (normal)
open scoped Real
variable {k : ℕ} {a b δ : ℝ} {U V : Fin k → Input k → ℝ} {c : Vec k}
  {f g : Input k → ℝ}

def backCoeff (a : ℝ) (U : Fin k → Input k → ℝ) (i j : Fin k) :=
  √a * ∫ s, U j s * shock i s ∂iid k

theorem noise_row (ha : 0 < a) (l : Fin k) : Bdd a (R l) :=
  (row_dot ha (shock_law l).measurable (shock_law l).measurable
    (shock_square l) (shock_square l)).bdd

theorem noise_col (a : ℝ) (l : Fin k) : Bdd a (C l) :=
  (col_dot a (shock_law l).measurable (shock_law l).measurable
    (shock_square l) (shock_square l)).bdd

theorem row_mixed (ha : 0 < a) (hu : Rows a b δ c U) (i j : Fin k) :
    Dot a (rowDir a U j) (R i) (backCoeff a U i j) := by
  have h := (row_dot ha (hu.measurable j) (shock_law i).measurable (hu.square j)
    (shock_square i)).smul (√a)⁻¹
  rw [← mul_assoc,show (√a)⁻¹*a = √a by
    exact (congrArg ((√a)⁻¹ * ·) (Real.mul_self_sqrt ha.le).symm).trans
      (inv_mul_cancel_left₀ (Real.sqrt_pos.mpr ha).ne' _)] at h
  exact h

theorem row_zero (ha : 0 < a) (hu : Rows a b δ c U) {i j : Fin k} (hij : i ≤ j) :
    Dot a (rowDir a U i) (R j) 0 := by
  have he := row_mixed ha hu j i
  rw [backCoeff,hu.cross hij,mul_zero] at he
  exact he

theorem col_mixed (a : ℝ) (hv : Cols δ c V) (i j : Fin k) :
    Dot a (C i) (colDir V j) (if i = j then c j/√δ else 0) := by
  have h := col_dot a (shock_law i).measurable (hv.measurable j)
    (shock_square i) (hv.square j)
  rw [hv.cross] at h
  exact h

end RegularCapacity.Empirical
end
