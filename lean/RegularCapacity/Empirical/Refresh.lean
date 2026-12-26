import RegularCapacity.Empirical.Operator

/-!
# Operator bound after changing one matrix response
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
variable {d e : World k → ℕ} {r s : World k → ℝ} {t u : ℝ}
variable {x z : Family d} {v y : Family e} {A : Matrices d e}

def replace (v : Family e) (A : Matrices d e) (z : Family d) : Matrices d e :=
  fun w => overwrite (v w) (A w) (z w)

theorem op_of_rms {p q : ℕ} {M : Rect p q} {N K : ℝ} (hN : 0 < N)
    (h : ∀ y, rms N (act N M y) ≤ K * rms N y) :
    Bound (scaled N M) (K^2) := by
  intro y
  have hg := h y
  rw [rms,rms,← mul_div_assoc,div_le_div_iff_of_pos_right (Real.sqrt_pos.mpr hN)] at hg
  have he := pow_le_pow_left₀ (length_nonneg _) hg 2
  rw [length_sq,mul_pow,length_sq] at he
  exact he

theorem Limited.refresh (hA : Limited a A) (hv : Dot a v v 1) (hz : Bdd a z) :
    Limited a (replace v A z) := by
  have hh := hz.sub (hA.bdd hv.unit_bdd)
  obtain ⟨C,hC,hz'⟩ := hh
  obtain ⟨D,hD,hv'⟩ := hv.unit_bdd
  obtain ⟨K,hK,ha⟩ := hA
  refine ⟨(√K+D*C)^2,sq_nonneg _,?_⟩
  filter_upwards [ha,hz',hv',large_size k a] with w hw h₁ h₂ hn
  apply op_of_rms hn
  intro y
  rw [replace,direct hn,add_mul, mul_right_comm D C]
  refine (rms_add _ _ _).trans (add_le_add (rms_act hw hK y) ?_)
  rw [rms_smul]
  exact mul_le_mul ((av_abs hn.le _ _).trans (mul_le_mul_of_nonneg_right h₂
    (rms_nonneg _ _))) h₁ (rms_nonneg _ _) (mul_nonneg hD (rms_nonneg _ _))

theorem close_of_eq {x z : Family d} (h : ∀ᶠ w in atLoad k a, x w = z w) : Close a x z := by
  unfold Close Small
  refine (tendsto_const_nhds (x := (0:ℝ))).congr' ?_
  filter_upwards [h] with w hw
  change 0 = rms (size w) (x w-z w)
  rw [hw,sub_self,rms_zero]

end RegularCapacity.Empirical
end

/-!
# One response installed, all later responses tracked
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
variable {d e : World k → ℕ} {r s : World k → ℝ} {t u : ℝ}
variable {x z : Family d} {v y : Family e} {A : Matrices d e}

theorem hit (A : Matrices d e) (hv : Dot a v v 1) (hz : Bdd a z) :
    Close a (applyMat (replace v A z) v) z := by
  have h := scale_close hz hv.one
  rw [one_smul] at h
  exact (close_of_eq (x := applyMat (replace v A z) v) (z := times (mag v) z)
    ((large_size k a).mono fun w hw => response hw (A w) (v w) (z w))).trans h

theorem keep (hA : Limited a A) (hv : Dot a v v 1) (hy : Dot a y y 1)
    (hz : Bdd a z) (he : Dot a v y 0) :
    Close a (applyMat (replace v A z) y) (applyMat A y) := by
  have ho := he.transport hv.unit_close hy.bdd
  have hb := hz.sub (hA.bdd hv.unit_bdd)
  have ht := scale_close hb (show Tendsto _ _ _ from ho)
  rw [zero_smul] at ht
  have hu := (close_refl a (applyMat A y)).add ht
  rw [add_zero] at hu
  refine (close_of_eq ?_).trans hu
  filter_upwards [large_size k a] with w hw
  exact direct hw (A w) (v w) (z w) (y w)

theorem gain (hA : Limited a A) (hv : Dot a v v 1) (hx : Bdd a x)
    (hs : Dot a x z t) (he : Dot a (applyMat (adj A) x) v 0) :
    Close a (applyMat (adj (replace v A z)) x) (applyMat (adj A) x + t • v) := by
  have hn := (he.symm.transport hv.unit_close (hA.adj.bdd hx)).symm
  have hd := (show Tendsto _ _ _ from hs).sub (show Tendsto _ _ _ from hn)
  rw [sub_zero] at hd
  have ht := (scale_close hv.unit_bdd hd).trans (hv.unit_close.smul t)
  refine (close_of_eq ?_).trans ((close_refl a (applyMat (adj A) x)).add ht)
  filter_upwards [large_size k a] with w hw
  exact Replacement.reverse hw (A w) (v w) (z w) (x w)

end RegularCapacity.Empirical
end

/-!
# Predictable corrections for the transpose calls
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
variable {i j : Fin k}

def interval (r : ℕ) (j : Fin k) := Finset.univ.filter (fun l : Fin k => r ≤ l.val ∧ l < j)

def history (a : ℝ) (U V : Fin k → Input k → ℝ) (r : ℕ) (j : Fin k) :=
  C j + ∑ l ∈ interval r j, backCoeff a U l j • colDir V l

def answer (a δ : ℝ) (c : Vec k) (U : Fin k → Input k → ℝ) (j : Fin k) :=
  R j + (c j/√δ) • rowDir a U j

theorem history_start (a : ℝ) (U V : Fin k → Input k → ℝ) (j : Fin k) :
    history a U V j.val j = C j := by
  have he : interval j.val j = ∅ := by
    ext l; simp [interval]
  rw [history,he,Finset.sum_empty,add_zero]

theorem history_next (a : ℝ) (U V : Fin k → Input k → ℝ) (hij : i < j) :
    history a U V i.val j = history a U V (i.val+1) j + backCoeff a U i j • colDir V i := by
  have he : interval i.val j = insert i (interval (i.val+1) j) := by
    ext l
    simp only [interval,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
    omega
  have hn : i ∉ interval (i.val+1) j := by simp [interval]
  rw [history,history,he,Finset.sum_insert hn]
  abel

theorem dot_empty {d : World k → ℕ} (a : ℝ) (x : Family d) :
    Dot a (0 : Family d) x 0 := by
  refine tendsto_const_nhds.congr ?_
  intro w
  change 0 = av (size w) 0 (x w)
  simp [av]

theorem dot_sum {d : World k → ℕ} {x : Family d} {y : Fin k → Family d}
    (s : Finset (Fin k)) (h : ∀ l ∈ s, Dot a (y l) x 0) : Dot a (∑ l ∈ s, y l) x 0 := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty];exact dot_empty a _
  | @insert l s hl ih =>
    rw [Finset.sum_insert hl]
    have he := ih (fun r hr => h r (Finset.mem_insert_of_mem hr))
    simpa only [zero_add] using (h l (Finset.mem_insert_self _ _)).add he

theorem history_orth (a : ℝ) (U : Fin k → Input k → ℝ) (hv : Cols δ c V) (hij : i < j) :
    Dot a (history a U V (i.val+1) j) (colDir V i) 0 := by
  have hm := col_mixed a hv j i
  rw [ite_eq_right hij.ne'] at hm
  have he : Dot a (∑ l ∈ interval (i.val+1) j, backCoeff a U l j • colDir V l)
      (colDir V i) 0 := by
    apply dot_sum
    intro l hl
    have hil : i < l := (Finset.mem_filter.mp hl).2.1
    have hh := (col_gram a hv l i).smul (backCoeff a U l j)
    rw [ite_eq_right hil.ne',mul_zero] at hh
    exact hh
  simpa only [history,zero_add] using hm.add he

theorem answer_orth (ha : 0 < a) (hu : Rows a b δ c U) (hij : i < j) :
    Dot a (answer a δ c U j) (rowDir a U i) 0 := by
  have hh := (row_gram ha hu j i).smul (c j/√δ)
  rw [ite_eq_right hij.ne',mul_zero] at hh
  simpa only [answer,zero_add] using (row_zero ha hu hij.le).symm.add hh

end RegularCapacity.Empirical
end

/-!
# Tracking the two products through a complete reverse step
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
variable {i j : Fin k}

def middle (a : ℝ) (U V : Fin k → Input k → ℝ) (i : Fin k) :=
  replace (colDir V i) (matrix a U V (i.val+1)) (R i)

theorem matrix_step (a : ℝ) (U V : Fin k → Input k → ℝ) (i : Fin k) :
    matrix a U V i.val =
      adj (replace (rowDir a U i) (adj (middle a U V i)) (C i)) :=
  funext fun w => Replacement.next a U V i w.2

theorem middle_limited (ha : 0 < a) (hu : Rows a b δ c U) (hv : Cols δ c V) (i : Fin k) :
    Limited a (middle a U V i) :=
  (limited hu hv i.isLt).refresh (col_diag a hv i) (noise_row ha i)

structure Products (a δ : ℝ) (c : Vec k) (U V : Fin k → Input k → ℝ) (i : ℕ)
    (j : Fin k) : Prop where
  forward : Close a (applyMat (matrix a U V i) (colDir V j)) (answer a δ c U j)
  backward : Close a (applyMat (adj (matrix a U V i)) (rowDir a U j)) (history a U V i j)

theorem diagonal (ha : 0 < a) (hu : Rows a b δ c U) (hv : Cols δ c V) (j : Fin k) :
    Products a δ c U V j.val j := by
  have hm := middle_limited ha hu hv j
  have hy := col_diag a hv j
  have hx := row_diag ha hu j
  have he : Close a (applyMat (middle a U V j) (colDir V j)) (R j) :=
    hit _ hy (noise_row ha j)
  have hc := (col_mixed a hv j j).symm
  rw [ite_eq_left rfl] at hc
  have ho := (row_zero ha hu (i := j) le_rfl).symm.transport he hx.bdd
  constructor
  · rw [matrix_step]
    exact (gain hm.adj hx hy.bdd hc ho).trans
      (he.add (close_refl a ((c j/√δ) • rowDir a U j)))
  rw [history_start,matrix_step]
  exact hit (adj (middle a U V j)) hx (noise_col a j)

theorem earlier (ha : 0 < a) (hu : Rows a b δ c U) (hv : Cols δ c V) (hij : i < j)
    (h : Products a δ c U V (i.val+1) j) : Products a δ c U V i.val j := by
  have hA := limited hu hv i.isLt
  have hB := middle_limited ha hu hv i
  have hxi := row_diag ha hu i
  have hxj := row_diag ha hu j
  have hyi := col_diag a hv i
  have hyj := col_diag a hv j
  have hr := row_gram ha hu i j
  have hs := col_gram a hv i j
  have ht := col_mixed a hv i j
  rw [ite_eq_right hij.ne] at hr hs ht
  have hy := (keep hA hyi hyj (noise_row ha i) hs).trans h.forward
  have h₁ := (answer_orth ha hu hij).transport hy hxi.bdd
  have h₂ := (history_orth a U hv hij).transport h.backward hyi.bdd
  constructor
  · rw [matrix_step]
    have hg := gain hB.adj hxi hyj.bdd ht.symm h₁
    rw [zero_smul,add_zero] at hg
    exact hg.trans hy
  rw [matrix_step,history_next a U V hij]
  have h₃ := gain hA hyi hxj.bdd (row_mixed ha hu i j) h₂
  exact (keep hB.adj hxi hxj (noise_col a i) hr).trans
    (h₃.trans (h.backward.add (close_refl a _)))

end RegularCapacity.Empirical
end
