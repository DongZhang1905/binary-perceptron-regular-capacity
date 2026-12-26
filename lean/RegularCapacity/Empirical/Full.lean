import RegularCapacity.Empirical.Refresh

/-!
# The coupled products on the original matrix at every fixed step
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

theorem products (ha : 0 < a) (hu : Rows a b δ c U) (hv : Cols δ c V) (j : Fin k)
    {r : ℕ} (hr : r ≤ j.val) : Products a δ c U V r j := by
  induction hr using Nat.decreasingInduction with
  | self => exact diagonal ha hu hv j
  | of_succ r hr ih =>
    let i : Fin k := ⟨r,hr.trans j.isLt⟩
    exact earlier ha hu hv (i := i) hr ih

def initial (a : ℝ) (U V : Fin k → Input k → ℝ) := matrix a U V 0

theorem forward (ha : 0 < a) (hu : Rows a b δ c U) (hv : Cols δ c V) (j : Fin k) :
    Close a (applyMat (initial a U V) (colDir V j)) (R j + (c j/√δ) • rowDir a U j) :=
  (products ha hu hv j (Nat.zero_le _)).forward

theorem backward (ha : 0 < a) (hu : Rows a b δ c U) (hv : Cols δ c V) (j : Fin k) :
    Close a (applyMat (adj (initial a U V)) (rowDir a U j))
      (C j + ∑ l ∈ Finset.univ.filter (· < j), backCoeff a U l j • colDir V l) := by
  simpa only [initial,history,interval,Nat.zero_le,true_and] using
    (products ha hu hv j (Nat.zero_le _)).backward

theorem close_sum {d : World k → ℕ} {x y : Fin k → Family d}
    (s : Finset (Fin k)) (h : ∀ l ∈ s, Close a (x l) (y l)) :
    Close a (∑ l ∈ s, x l) (∑ l ∈ s, y l) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty];exact close_refl _ _
  | @insert l s hl ih =>
    rw [Finset.sum_insert hl,Finset.sum_insert hl]
    exact (h l (Finset.mem_insert_self _ _)).add
      (ih (fun r hr => h r (Finset.mem_insert_of_mem hr)))

def ideal (δ : ℝ) (V : Fin k → Input k → ℝ) := ∑ j, √δ • colDir V j

def prediction (a δ : ℝ) (c : Vec k) (U : Fin k → Input k → ℝ) :=
  ∑ j, √δ • answer a δ c U j

theorem response_ideal (ha : 0 < a) (hu : Rows a b δ c U) (hv : Cols δ c V) :
    Close a (applyMat (initial a U V) (ideal δ V)) (prediction a δ c U) := by
  have he : applyMat (initial a U V) (ideal δ V) =
      ∑ j, √δ • applyMat (initial a U V) (colDir V j) := by
    funext w
    simp only [applyMat,Replacement.act,ideal,Finset.sum_apply,Pi.smul_apply,Matrix.mulVec_sum,Matrix.mulVec_smul]
  rw [he]
  exact close_sum _ (fun j _ => (forward ha hu hv j).smul _)

end RegularCapacity.Empirical
end

/-!
# Exact terminal signs and the limiting deficit of the predicted margins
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

theorem ideal_eq (δ : ℝ) (V : Fin k → Input k → ℝ) (w : World k) (j : Fin (n w)) :
    ideal δ V w j = Sampling.endpoint δ V (colDeck w.2 j) := by
  simp only [ideal,colDir,colSample,coord,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    Sampling.endpoint]

theorem signs (a : ℝ) (hv : Cols δ c V) :
    ∀ᶠ w in atLoad k a, ∀ j, ideal δ V w j = 1 ∨ ideal δ V w j = -1 := by
  simp_rw [ideal_eq]
  exact full_sample (X := fun d : ℕ × ℕ => colDeck (m := d.1) (n := d.2) (k := k))
    (fun _ => colDeck_law _ _ _) hv.sign

def deficit (b : ℝ) {p : ℕ} (x : Vec p) (i : Fin p) := max (b-x i) 0

def deficits (b : ℝ) {d : World k → ℕ} (x : Family d) (w : World k) :=
  deficit b (x w)

theorem pred_eq (hd : 0 < δ) (a : ℝ) (c : Vec k) (U : Fin k → Input k → ℝ)
    (w : World k) (r : Fin (m w)) :
    prediction a δ c U w r = offset δ (rowDeck w.2 r) +
      (√a)⁻¹ * ∑ i, c i * U i (rowDeck w.2 r) := by
  simp only [prediction,answer,rowDir,R,rowSample,coord,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,Pi.add_apply,shock,offset,mul_add,Finset.sum_add_distrib]
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  field_simp

theorem pred_scale (hd : 0 < δ) (ha : 0 < a) (b : ℝ) (c : Vec k)
    (U : Fin k → Input k → ℝ) (w : World k) (r : Fin (m w)) :
    shortfall a b δ c U (rowDeck w.2 r) =
      √a * deficits b (prediction a δ c U) w r := by
  rw [shortfall,deficits,deficit,pred_eq hd,mul_max_of_nonneg _ _ (Real.sqrt_nonneg _),mul_zero]
  congr 1
  rw [← sub_sub,mul_sub _ (_-_) _,mul_inv_cancel_left₀ (Real.sqrt_pos.mpr ha).ne']

def meanSq (b : ℝ) {d : World k → ℕ} (x : Family d) (w : World k) :=
  (mag (deficits b x) w)^2

theorem predicted (hd : 0 < δ) (ha : 0 < a) (hu : Rows a b δ c U) :
    Tendsto (meanSq b (prediction a δ c U)) (atLoad k a)
      (𝓝 (∫ s, shortfall a b δ c U s ^ 2 ∂iid k)) := by
  have hm := (shortfall_meas hu.measurable a b δ c).pow_const 2
  have he := (row_mean ha hm hu.int.integrable_sq).div_const a
  rw [mul_div_cancel_left₀ _ ha.ne'] at he
  refine he.congr fun w => ?_
  simp only [meanSq,mag,rms_sq (size_nonneg w),av,dotProduct,← sq,
    pred_scale hd ha,mul_pow,Real.sq_sqrt ha.le,← Finset.mul_sum]
  rw [mul_div_assoc,mul_div_cancel_left₀ _ ha.ne']

end RegularCapacity.Empirical
end

/-!
# Squared deficits on the actual design in the ideal coupling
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
variable {x y z w' : Family d} {A : Matrices d e}

theorem deficit_lip (b : ℝ) {p : ℕ} (x y : Vec p) (N : ℝ) :
    rms N (deficit b x-deficit b y) ≤ rms N (x-y) := by
  refine div_le_div_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
  apply Finset.sum_le_sum
  intro i _
  simp only [Pi.sub_apply,deficit]
  apply sq_le_sq.mpr
  rw [abs_le]
  constructor
  · rw [neg_le_sub_iff_le_add]
    apply max_le
    · linarith [le_max_left (b-x i) 0,le_abs_self (x i-y i)]
    exact add_nonneg (le_max_right _ _) (abs_nonneg _)
  rw [sub_le_iff_le_add]
  apply max_le
  · linarith [le_max_left (b-y i) 0,neg_le_abs (x i-y i)]
  exact add_nonneg (abs_nonneg _) (le_max_right _ _)

theorem Close.deficit (h : Close a x y) (b : ℝ) :
    Close a (deficits b x) (deficits b y) :=
  Small.of_le (show Tendsto _ _ _ from h)
    (Eventually.of_forall fun w => deficit_lip b (x w) (y w) (size w))

theorem Close.mag (h : Close a x y) :
    Tendsto (fun w => Empirical.mag x w-Empirical.mag y w) (atLoad k a) (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto _ _ _ from h) (fun _ => norm_nonneg _) (fun w => ?_)
  rw [Real.norm_eq_abs,abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add]
    exact div_le_trans w (x w) (y w)
  · rw [sub_le_iff_le_add]
    have he : rms (size w) (y w-x w) = rms (size w) (x w-y w) := by
      rw [← neg_sub (x w),rms_neg]
    exact (div_le_trans w (y w) (x w)).trans_eq (congrArg (· + Empirical.mag x w) he)
where
  div_le_trans (w : World k) (x y : Vec (d w)) :
      rms (size w) x ≤ rms (size w) (x-y) + rms (size w) y := by
    simpa only [sub_add_cancel] using rms_add (size w) (x-y) y

theorem Close.mag_limit (h : Close a x y)
    (hy : Tendsto (Empirical.mag y) (atLoad k a) (𝓝 t)) :
    Tendsto (Empirical.mag x) (atLoad k a) (𝓝 t) := by
  simpa only [sub_add_cancel,zero_add] using h.mag.add hy

theorem actual (hd : 0 < δ) (ha : 0 < a) (hu : Rows a b δ c U) (hv : Cols δ c V) :
    Tendsto (mag (deficits b (applyMat (initial a U V) (ideal δ V)))) (atLoad k a)
      (𝓝 (√(∫ s, shortfall a b δ c U s ^ 2 ∂iid k))) := by
  apply ((response_ideal ha hu hv).deficit b).mag_limit
  exact (predicted hd ha hu).sqrt.congr fun w => Real.sqrt_sq (mag_nonneg _ w)

end RegularCapacity.Empirical
end

/-!
# Ideal coupled signs with arbitrarily small normalized shortfall at a fixed positive margin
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

theorem resolution {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, ∃ k : ℕ, Uniform δ k ∧ √δ < ε := by
  obtain ⟨r,hr⟩ := exists_nat_one_div_lt (pow_pos he 2)
  exact ⟨1/(r+1:ℝ),r+1,⟨by positivity,by rw [Nat.cast_add_one,mul_div_cancel₀ _ (by positivity)]⟩,
    (Real.sqrt_lt' he).mpr hr⟩

theorem ideal_shortfall (ha : 0 < a) (h : a < Canonical.value) :
    ∃ b > 0, ∀ ε > 0, ∃ δ : ℝ, ∃ k : ℕ, ∃ (c : Vec k) (U V : Fin k → Input k → ℝ),
      Uniform δ k ∧ Rows a b δ c U ∧ Cols δ c V ∧
      ∀ᶠ w in atLoad k a,
        (∀ j, ideal δ V w j = 1 ∨ ideal δ V w j = -1) ∧
        mag (deficits b (applyMat (initial a U V) (ideal δ V))) w < ε := by
  obtain ⟨b,hb,hc⟩ := controls ha.le h
  refine ⟨b,hb,fun ε he => ?_⟩
  obtain ⟨δ,k,hd,hl⟩ := resolution he
  obtain ⟨c,U,V,hu,hv⟩ := hc hd
  have hlim := actual hd.1 ha hu hv
  have hε := (Real.sqrt_le_sqrt hu.error).trans_lt hl
  have hf := hlim.eventually (gt_mem_nhds hε)
  refine ⟨δ,k,c,U,V,hd,hu,hv,?_⟩
  filter_upwards [signs a hv,hf] with w h₁ h₂
  exact ⟨h₁,h₂⟩

end RegularCapacity.Empirical
end
