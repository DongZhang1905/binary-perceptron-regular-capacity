import RegularCapacity.Readout.Samples

/-!
# Quantities observable from the independent seed and the raw design
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Readout

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Empirical
open scoped Real
variable {k i p q : ℕ} {a b δ : ℝ} {U V : Fin k → Input k → ℝ} {c : Vec k}
  {f g : Input k → ℝ} {ε : ℝ}
variable {s : Side} {x y : Family (width k s)}

abbrev Raw (k p q : ℕ) := Tape k p q × Rect p q
abbrev experiment (k p q : ℕ) := (tapes k p q).prod (matrixLaw p q)
abbrev Space (k : ℕ) := Σ d : ℕ × ℕ, Raw k d.1 d.2
abbrev typical (k : ℕ) (a : ℝ) := high (regime a) (fun d => experiment k d.1 d.2)

def output (P : Code k s) (z : Raw k p q) := eval z.1 (scaled q z.2) P

theorem eval_cont {T : Type*} [TopologicalSpace T] {e : T → Tape k p q}
    {A : T → Matrix (Fin p) (Fin q) ℝ} (he : Continuous e) (hA : Continuous A)
    (P : Code k s) : Continuous (fun t => eval (e t) (A t) P) := by
  induction P with
  | one => exact continuous_const
  | @aux s j =>
    cases s
    · exact (continuous_apply j).comp he.fst
    · exact (continuous_apply j).comp he.snd
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | scale r _ h => exact h.const_smul (r:ℝ)
  | pos _ h =>
    simp only [eval]
    exact continuous_pi fun i => ((continuous_apply i).comp h).max continuous_const
  | mul _ h => exact hA.matrix_mulVec h
  | trans _ h => exact hA.matrix_transpose.matrix_mulVec h

theorem output_cont (P : Code k s) (p q : ℕ) : Continuous (output (p := p) (q := q) P) := by
  have h : Continuous (fun z : Raw k p q => scaled q z.2) := by
    unfold scaled
    exact (show Continuous (fun z : Raw k p q => Matrix.of z.2) from continuous_snd).const_smul (√(q:ℝ))⁻¹
  exact eval_cont continuous_fst h P

def residual (x : Vec q) : Vec q := fun j => |x j| - 1

def good (b ε : ℝ) (P : Code k .col) (z : Raw k p q) :=
  rms q (residual (output P z)) < ε ∧
    rms q (Empirical.deficit b (scaled q z.2 *ᵥ output P z)) < ε

theorem rms_cont (N : ℝ) (p : ℕ) : Continuous (@rms p N) := by
  unfold rms Obstruction.length energy
  fun_prop

theorem good_meas (P : Code k .col) (b ε : ℝ) (p q : ℕ) :
    MeasurableSet {z : Raw k p q | good b ε P z} := by
  have h := output_cont P p q
  have ha : Continuous (fun z : Raw k p q => scaled q z.2) :=
    (show Continuous (fun z : Raw k p q => Matrix.of z.2) from continuous_snd).const_smul (√(q:ℝ))⁻¹
  have hv := ha.matrix_mulVec h
  have h₁ : Continuous (fun z : Raw k p q => residual (output P z)) :=
    continuous_pi fun j => ((continuous_apply j).comp h).abs.sub continuous_const
  have h₂ : Continuous (fun z : Raw k p q =>
      Empirical.deficit b (scaled q z.2 *ᵥ output P z)) :=
    continuous_pi fun j => (continuous_const.sub
      ((continuous_apply j).comp hv)).max continuous_const
  exact (measurableSet_lt ((rms_cont q q).comp h₁).measurable measurable_const).inter
    (measurableSet_lt ((rms_cont q p).comp h₂).measurable measurable_const)

end RegularCapacity.Readout
end

/-!
# Transfer the coupled estimates to the observable input law
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Readout

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Empirical
open scoped Real
variable {k i p q : ℕ} {a b δ : ℝ} {U V : Fin k → Input k → ℝ} {c : Vec k}
  {f g : Input k → ℝ} {ε : ℝ}
variable {s : Side} {x y : Family (width k s)}

def reveal (a : ℝ) (U V : Fin k → Input k → ℝ) (w : World k) : Raw k (m w) (n w) :=
  (w.2.1,initial a U V w)

theorem transfer (hu : Rows a b δ c U) (hv : Cols δ c V)
    {P : ∀ p q, Raw k p q → Prop} (hm : ∀ p q, MeasurableSet {z | P p q z})
    (h : ∀ᶠ w in atLoad k a, P (m w) (n w) (reveal a U V w)) :
    ∀ᶠ w in typical k a, P w.1.1 w.1.2 w.2 := by
  apply high_iff.mpr
  refine (high_iff.mp h).congr fun d => ?_
  have hj := joint hu hv d.1 d.2 (Nat.zero_le k)
  exact congrArg ENNReal.toReal
    (hj.measure_preimage (hm d.1 d.2).compl.nullMeasurableSet)

theorem rms_residual (N : ℝ) (x y : Vec q) (hy : ∀ j, y j = 1 ∨ y j = -1) :
    rms N (residual x) ≤ rms N (x-y) := by
  refine div_le_div_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
  apply Finset.sum_le_sum
  intro j _
  have h : |y j| = 1 := by rcases hy j with h|h <;> simp [h]
  simp only [residual,Pi.sub_apply]
  rw [← h]
  exact sq_le_sq.mpr (abs_abs_sub_abs_le_abs_sub _ _)

theorem deficit_bound {K : ℝ} {A : Matrix (Fin p) (Fin q) ℝ}
    (hK : 0 ≤ K) (hA : Bound A K) (b N : ℝ) (x y : Vec q) :
    rms N (Empirical.deficit b (A *ᵥ x)) ≤
      √K * rms N (x-y) + rms N (Empirical.deficit b (A *ᵥ y)) := by
  have he := rms_add N (Empirical.deficit b (A *ᵥ x) - Empirical.deficit b (A *ᵥ y))
    (Empirical.deficit b (A *ᵥ y))
  rw [sub_add_cancel] at he
  refine he.trans (add_le_add ?_ le_rfl)
  refine (deficit_lip b _ _ N).trans ?_
  rw [← mulVec_sub,rms,rms,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (Obstruction.bounded hA hK _) (Real.sqrt_nonneg _)

end RegularCapacity.Readout
end

/-!
# A fixed rational initializer on independent Gaussian inputs
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Readout

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Empirical
open scoped Real
variable {k i p q : ℕ} {a b δ : ℝ} {U V : Fin k → Input k → ℝ} {c : Vec k}
  {f g : Input k → ℝ} {ε : ℝ}
variable {s : Side} {x y : Family (width k s)}

theorem good_of_close {P : Code k .col} {z : Raw k p q} {y : Vec q} {K : ℝ}
    (hK : 0 ≤ K) (hA : Bound (scaled q z.2) K)
    (hy : ∀ j, y j = 1 ∨ y j = -1)
    (hd : rms q (Empirical.deficit b (scaled q z.2 *ᵥ y)) < ε/2)
    (he : 0 < ε) (hx : rms q ((show Vec q from output P z) - y) < min ε ((ε/2)/(√K+1))) :
    good b ε P z := by
  refine ⟨(rms_residual q _ _ hy).trans_lt (lt_min_iff.mp hx).1,?_⟩
  apply (deficit_bound hK hA _ _ _ y).trans_lt
  have hb := budget (Real.sqrt_nonneg _) (half_pos he) (lt_min_iff.mp hx).2
  exact (add_lt_add hb hd).trans_eq (add_halves _)

theorem program (ha : 0 < a) (h : a < Canonical.value) :
    ∃ b > 0, ∀ ε > 0, ∃ k : ℕ, ∃ P : Code k .col,
      ∀ᶠ w in typical k a, good b ε P w.2 := by
  obtain ⟨b,hb,h₀⟩ := ideal_shortfall ha h
  refine ⟨b,hb,fun ε he => ?_⟩
  obtain ⟨δ,k,c,U,V,_,hu,hv,hi⟩ := h₀ _ (half_pos he)
  obtain ⟨P,hP⟩ := (initialized ha hu hv).approx
    (min ε ((ε/2)/(√(level a)+1))) (by positivity)
  refine ⟨k,P,?_⟩
  apply transfer hu hv (P := fun _ _ => good b ε P) (good_meas P b ε)
  filter_upwards [hi,hP,operator hu hv (Nat.zero_le k)] with w hw hp hw'
  exact good_of_close (level_nonneg a) hw' hw.1 hw.2 he hp

end RegularCapacity.Readout
end

/-!
# Rounding the initializer and controlling its normalized deficit
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Readout

open MeasureTheory Filter Topology Set
open Matrix Spectral Sampling Replacement Empirical
open scoped Real
variable {k i p q : ℕ} {a b δ : ℝ} {U V : Fin k → Input k → ℝ} {c : Vec k}
  {f g : Input k → ℝ} {ε : ℝ}
variable {s : Side} {x y : Family (width k s)}

def sign (x : Vec q) : Vec q := fun j => if 0 ≤ x j then 1 else -1

theorem sign_abs (x : Vec q) (j : Fin q) : |sign x j| = 1 := by
  unfold sign
  split <;> norm_num

theorem residual_eq (N : ℝ) (x : Vec q) :
    rms N (sign x - x) = rms N (residual x) := by
  unfold rms Obstruction.length energy
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  simp only [Pi.sub_apply,sign,residual]
  split
  · next h => rw [abs_of_nonneg h];ring
  next h => rw [abs_of_neg (not_le.mp h)];ring

def result (P : Code k .col) (z : Raw k p q) : Vec q := sign (output P z)

theorem result_signed (P : Code k .col) (z : Raw k p q) (j : Fin q) :
    |result P z j| = 1 := sign_abs _ j

theorem raw_bound (k : ℕ) (a : ℝ) :
    ∀ᶠ w in typical k a, Bound (scaled w.1.2 w.2.2) (level a) := by
  apply high_iff.mpr
  have hn : Tendsto (fun d : ℕ × ℕ => (d.2:ℝ)) (regime a) atTop :=
    tendsto_natCast_atTop_atTop.comp (n_top a)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((Gaussian.tail_limit zero_lt_one).comp hn) (Eventually.of_forall fun _ => risk_nonneg) ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0),
    (aspect a).eventually_le_const (show a < |a|+1 by linarith [le_abs_self a])] with d hd he
  have h := subentries hd (show MeasurePreserving Prod.snd (experiment k d.1 d.2)
    (matrixLaw d.1 d.2) from measurePreserving_snd)
  refine h.operator hd (show 0 < |a|+1 by positivity) zero_lt_one zero_lt_one ?_ ?_ le_rfl
  · rw [Fintype.card_fin]; exact (div_le_iff₀ hd).mp he
  rw [Fintype.card_fin]
  exact le_mul_of_one_le_left hd.le (le_add_of_nonneg_left (abs_nonneg _))

theorem signed_initializer (ha : 0 < a) (h : a < Canonical.value) :
    ∃ b > 0, ∀ ε > 0, ∃ k : ℕ, ∃ P : Code k .col,
      ∀ᶠ w in typical k a, (∀ j, |result P w.2 j| = 1) ∧
        rms w.1.2 (residual (output P w.2)) < ε ∧
        rms w.1.2 (Empirical.deficit b (scaled w.1.2 w.2.2 *ᵥ result P w.2)) < ε := by
  obtain ⟨b,hb,h₀⟩ := program ha h
  refine ⟨b,hb,fun ε he => ?_⟩
  obtain ⟨k,P,hP⟩ := h₀ (min (ε/2) ((ε/2)/(√(level a)+1))) (by positivity)
  refine ⟨k,P,?_⟩
  filter_upwards [hP,raw_bound k a] with w hw hA
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hw.1
  refine ⟨result_signed _ _,h₁.trans (half_lt_self he),?_⟩
  apply (deficit_bound (level_nonneg _) hA _ _ _ (output P w.2)).trans_lt
  erw [result,residual_eq]
  exact (add_lt_add (budget (Real.sqrt_nonneg _) (half_pos he) h₂)
    (lt_min_iff.mp hw.2).1).trans_eq (add_halves _)

end RegularCapacity.Readout
end
