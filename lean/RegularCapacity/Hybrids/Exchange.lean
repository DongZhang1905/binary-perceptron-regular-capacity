import RegularCapacity.Hybrids.Tail

/-!
# One fresh scalar and the common product experiment
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Hybrids

open MeasureTheory Filter Topology Set
open ProbabilityTheory Spectral Variation
open scoped Real
variable {E : Type} [Fintype E] [DecidableEq E] {σ : NNReal} {R D B : ℝ}
  {α β γ : E → Measure ℝ} [∀ i, IsProbabilityMeasure (α i)]
  [∀ i, IsProbabilityMeasure (β i)] [∀ i, IsProbabilityMeasure (γ i)]
  {x : E → ℝ} {F : (E → ℝ) → ℝ} {S : Finset E}

def renew (i : E) (z : (E → ℝ) × ℝ) := Function.update z.1 i z.2

omit [Fintype E] in
theorem renew_cont (i : E) : Continuous (renew i) := continuous_update _

theorem renew_law (i : E) (h : ∀ j, j ≠ i → α j = β j) :
    MeasurePreserving (renew i) ((Measure.pi α).prod (β i)) (Measure.pi β) := by
  have hm := (renew_cont i).measurable
  refine ⟨hm,(Measure.pi_eq ?_).symm⟩
  intro U hU
  let I := Finset.univ.erase i
  have he : renew i ⁻¹' (univ.pi U) = (I : Set E).pi U ×ˢ U i := by
    ext z
    constructor
    · intro hz
      refine ⟨fun j hj => ?_,?_⟩
      · have hn := (Finset.mem_erase.mp hj).1
        simpa only [renew,Function.update_of_ne hn] using (hz j (mem_univ j))
      simpa only [renew,Function.update_self] using (hz i (mem_univ i))
    rintro ⟨hz,hy⟩ j _
    by_cases hj : j = i
    · subst j;simpa only [renew,Function.update_self] using hy
    simpa only [renew,Function.update_of_ne hj] using hz j
      (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩)
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hU),he,Measure.prod_prod,
    Measure.pi_pi_finset,mul_comm]
  have hh : ∏ j ∈ I, α j (U j) = ∏ j ∈ I, β j (U j) :=
    Finset.prod_congr rfl fun j hj => by rw [h j (Finset.mem_erase.mp hj).1]
  rw [hh]
  exact Finset.mul_prod_erase _ (fun j => β j (U j)) (Finset.mem_univ i)

def read (F : (E → ℝ) → ℝ) (i : E) (ν : Measure ℝ) (x : E → ℝ) :=
  ∫ t, F (Function.update x i t) ∂ν

theorem read_int (i : E) (ν : Measure ℝ) [IsProbabilityMeasure ν] (hf : Continuous F)
    (hF : ∀ x, |F x| ≤ 1) : Integrable (read F i ν) (Measure.pi α) := by
  have ht : Integrable (F ∘ renew i) ((Measure.pi α).prod ν) :=
    int_one (hf.comp (renew_cont i)).measurable (fun _ => hF _)
  exact ht.integral_prod_left

theorem read_law (i : E) (h : ∀ j, j ≠ i → α j = β j)
    (hf : Continuous F) (hF : ∀ x, |F x| ≤ 1) :
    (∫ x, read F i (β i) x ∂Measure.pi α) = ∫ x, F x ∂Measure.pi β := by
  have ht : Integrable (F ∘ renew i) ((Measure.pi α).prod (β i)) :=
    int_one (hf.comp (renew_cont i)).measurable (fun _ => hF _)
  exact (integral_prod _ ht).symm.trans (Polarization.pull (renew_law i h) hf.aestronglyMeasurable)

end RegularCapacity.Hybrids
end

/-!
# A single common experiment for the sum of the coordinate differences
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Hybrids

open MeasureTheory Filter Topology Set
open ProbabilityTheory Spectral Variation
open scoped Real
variable {E : Type} [Fintype E] [DecidableEq E] {σ : NNReal} {R D B : ℝ}
  {α β γ : E → Measure ℝ} [∀ i, IsProbabilityMeasure (α i)]
  [∀ i, IsProbabilityMeasure (β i)] [∀ i, IsProbabilityMeasure (γ i)]
  {x : E → ℝ} {F : (E → ℝ) → ℝ} {S : Finset E}

def mixed (α β : E → Measure ℝ) (S : Finset E) (i : E) := if i ∈ S then α i else β i

instance mixed_prob (S : Finset E) (i : E) : IsProbabilityMeasure (mixed α β S i) := by
  unfold mixed
  split <;> infer_instance

omit [Fintype E] [∀ i, IsProbabilityMeasure (α i)] [∀ i, IsProbabilityMeasure (β i)] in
theorem coincide (S : Finset E) (i j : E) (h : j ≠ i) :
    mixed α β S j = mixed α β (insert i S) j ∧
    mixed α β S j = mixed α β (S.erase i) j := by
  simp [mixed,h]

def value (F : (E → ℝ) → ℝ) (α β : E → Measure ℝ) (S : Finset E) :=
  ∫ x, F x ∂Measure.pi (mixed α β S)

def slope (F : (E → ℝ) → ℝ) (α β : E → Measure ℝ) (x : E → ℝ) :=
  ∑ i, (read F i (α i) x - read F i (β i) x)

theorem slope_int (hf : Continuous F) (hF : ∀ x, |F x| ≤ 1) :
    Integrable (slope F α β) (Measure.pi γ) :=
  integrable_finsetSum _ fun i _ =>
    (read_int i (α i) hf hF).sub (read_int i (β i) hf hF)

theorem slope_eq (S : Finset E) (hf : Continuous F) (hF : ∀ x, |F x| ≤ 1) :
    ∑ i, step i (value F α β) S =
      ∫ x, slope F α β x ∂Measure.pi (mixed α β S) := by
  unfold slope
  have ha := fun i => read_int (α := mixed α β S) i (α i) hf hF
  have hb := fun i => read_int (α := mixed α β S) i (β i) hf hF
  have hI (i : E) : Integrable (fun x => read F i (α i) x - read F i (β i) x)
      (Measure.pi (mixed α β S)) := (ha i).sub (hb i)
  rw [integral_finsetSum _ (fun i _ => hI i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h₁ := read_law i (fun j hj => (coincide (α := α) (β := β) S i j hj).1) hf hF
  have h₂ := read_law i (fun j hj => (coincide (α := α) (β := β) S i j hj).2) hf hF
  rw [show mixed α β (insert i S) i = α i by simp [mixed]] at h₁
  rw [show mixed α β (S.erase i) i = β i by simp [mixed]] at h₂
  rw [integral_sub (ha i) (hb i),h₁,h₂]
  rfl

theorem slope_bound (hF : ∀ x, |F x| ≤ 1) (x : E → ℝ) :
    |slope F α β x| ≤ (Fintype.card E:ℝ)*2 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have he (i : E) (ν : Measure ℝ) [IsProbabilityMeasure ν] : |read F i ν x| ≤ 1 :=
    mean_one fun _ => hF _
  calc
    _ ≤ ∑ _ : E, (2:ℝ) := Finset.sum_le_sum fun i _ =>
      (abs_sub _ _).trans ((add_le_add (he i (α i)) (he i (β i))).trans_eq (by norm_num))
    _ = _ := by simp

end RegularCapacity.Hybrids
end

/-!
# Local control of the full probability derivative
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Hybrids

open MeasureTheory Filter Topology Set
open ProbabilityTheory Spectral Variation
open scoped Real
variable {E : Type} [Fintype E] [DecidableEq E] {σ : NNReal} {R D B : ℝ}
  {α β γ : E → Measure ℝ} [∀ i, IsProbabilityMeasure (α i)]
  [∀ i, IsProbabilityMeasure (β i)] [∀ i, IsProbabilityMeasure (γ i)]
  {x : E → ℝ} {F : (E → ℝ) → ℝ} {S : Finset E}

def along (F : (E → ℝ) → ℝ) (x : E → ℝ) (R : ℝ) (i : E) (t : ℝ) :=
  F (Function.update x i (x i+(2*R)*t))

omit [Fintype E] in
theorem along_cont (hf : Continuous F) (x : E → ℝ) (R : ℝ) (i : E) :
    Continuous (along F x R i) :=
  hf.comp (continuous_const.update i
    (continuous_const.add (continuous_const.mul continuous_id)))

omit [Fintype E] in
theorem along_eq (F : (E → ℝ) → ℝ) (hR : 1 ≤ R) (x : E → ℝ) (i : E) (t : ℝ) :
    along F x R i ((t-x i)/(2*R)) = F (Function.update x i t) := by
  rw [along,mul_div_cancel₀ _ (by linarith : 2*R ≠ 0),add_sub_cancel]

theorem local_sum (hα : ∀ i, Law σ (α i)) (hβ : ∀ i, Law σ (β i))
    (hf : Continuous F) (hF : ∀ x, |F x| ≤ 1) (hR : 1 ≤ R) (hx : ∀ i, |x i| ≤ R)
    (hd : Quadratic D (F x) (along F x R)) :
    |slope F α β x| ≤ 2*(3*D + Fintype.card E * cost σ R) := by
  choose r hr hmax using fun i => worst (F x) (along_cont hf x R i)
  have he (i : E) : |read F i (α i) x - read F i (β i) x| ≤
      2*(discrepancy (along F x R i) (F x) (r i) + cost σ R) := by
    have h := (hα i).pair (hβ i) hR (hx i) (hF x) (along_cont hf x R i)
      (fun _ => hF _) (hmax i)
    simpa only [along_eq F hR,read] using h
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun i _ => he i)).trans ?_)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (hd.replace hr) le_rfl) (by norm_num)

theorem Law.tail {ν : Measure ℝ} [IsProbabilityMeasure ν] (h : Law σ ν) (R : ℝ) :
    risk ν (fun x => |x| ≤ R) ≤ cost σ R := by
  obtain ⟨hi,he⟩ := decay_int h.mgf R
  let S := {x : ℝ | ¬ |x| ≤ R}
  have hm : MeasurableSet S := (measurableSet_le measurable_id.abs measurable_const).compl
  have hl : S.indicator (fun _ => (1:ℝ)) ≤ fun x => decay R x := by
    intro x
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      exact le_trans (by nlinarith only [sq_nonneg x] : 1 ≤ 4*(1+x^2))
        (dominates (not_le.mp hx).le)
    rw [indicator_of_notMem hx]
    exact decay_nonneg _ _
  have ht := integral_mono ((integrable_const 1).indicator hm) hi hl
  rw [integral_indicator hm,setIntegral_const,smul_eq_mul,mul_one] at ht
  exact ht.trans he

end RegularCapacity.Hybrids
end

/-!
# Tail control and integration of the interpolation derivative
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Hybrids

open MeasureTheory Filter Topology Set
open ProbabilityTheory Spectral Variation
open scoped Real
variable {E : Type} [Fintype E] [DecidableEq E] {σ : NNReal} {R D B : ℝ}
  {α β γ : E → Measure ℝ} [∀ i, IsProbabilityMeasure (α i)]
  [∀ i, IsProbabilityMeasure (β i)] [∀ i, IsProbabilityMeasure (γ i)]
  {x : E → ℝ} {F : (E → ℝ) → ℝ} {S : Finset E}

theorem expect {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {g : Ω → ℝ} {P : Ω → Prop} {b d r : ℝ} (hi : Integrable g μ)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (h₁ : ∀ ω, |g ω| ≤ b)
    (h₂ : ∀ ω, P ω → |g ω| ≤ d) (hp : risk μ P ≤ r) :
    |∫ ω, g ω ∂μ| ≤ d + b*r := by
  let S := toMeasurable μ {ω | ¬ P ω}
  have hm : MeasurableSet S := measurableSet_toMeasurable _ _
  have hs : μ.real S ≤ r := by
    simpa only [Measure.real,S,measure_toMeasurable,risk] using hp
  have hh : (fun ω => |g ω|) ≤ (fun _ => d) + S.indicator (fun _ => b) := by
    intro ω
    rw [Pi.add_apply]
    by_cases h : ω ∈ S
    · rw [indicator_of_mem h]; exact (h₁ ω).trans (le_add_of_nonneg_left hd)
    rw [indicator_of_notMem h,add_zero]
    exact h₂ ω (by by_contra h'; exact h (subset_toMeasurable _ _ h'))
  have ht := integral_mono hi.abs ((integrable_const d).add ((integrable_const b).indicator hm)) hh
  refine abs_integral_le_integral_abs.trans (ht.trans ?_)
  rw [integral_add' (integrable_const _) ((integrable_const _).indicator hm),integral_const,
    probReal_univ,one_smul,integral_indicator hm,setIntegral_const,smul_eq_mul,mul_comm]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hs hb)

omit [DecidableEq E] in
theorem tails (hα : ∀ i, Law σ (α i)) (R : ℝ) :
    risk (Measure.pi α) (fun x => ∀ i, |x i| ≤ R) ≤ Fintype.card E * cost σ R := by
  apply risk_all (P := fun (i : E) (x : E → ℝ) => |x i| ≤ R)
  intro i
  have hm : MeasurableSet {y : ℝ | ¬ |y| ≤ R} :=
    (measurableSet_le measurable_id.abs measurable_const).compl
  exact ((measurePreserving_eval α i).measureReal_preimage hm.nullMeasurableSet).trans_le
    ((hα i).tail R)

omit [Fintype E] [∀ i, IsProbabilityMeasure (α i)] [∀ i, IsProbabilityMeasure (β i)] in
theorem mixed_laws (hα : ∀ i, Law σ (α i)) (hβ : ∀ i, Law σ (β i)) (S : Finset E) :
    ∀ i, Law σ (mixed α β S i) := by
  intro i
  unfold mixed
  split
  · exact hα i
  exact hβ i

def charge (σ : NNReal) (R D B n : ℝ) :=
  2*(3*D + n*cost σ R) + n*2*(B+n*cost σ R)

theorem bound (hα : ∀ i, Law σ (α i)) (hβ : ∀ i, Law σ (β i))
    (hf : Continuous F) (hF : ∀ x, |F x| ≤ 1) (hR : 1 ≤ R) (hD : 0 ≤ D)
    (P : (E → ℝ) → Prop) (hP : ∀ S, risk (Measure.pi (mixed α β S)) P ≤ B)
    (hd : ∀ x, P x → Quadratic D (F x) (along F x R)) :
    |(∫ x, F x ∂Measure.pi α) - ∫ x, F x ∂Measure.pi β| ≤ charge σ R D B (Fintype.card E) := by
  have h : |value F α β Finset.univ - value F α β ∅| ≤ charge σ R D B (Fintype.card E) := by
    apply compare
    intro S
    rw [slope_eq S hf hF]
    have hn := cost_nonneg σ R
    exact expect (slope_int hf hF) (by positivity) (by positivity) (slope_bound hF)
      (fun x hx => local_sum hα hβ hf hF hR hx.2 (hd x hx.1))
      (risk_and (hP S) (tails (mixed_laws hα hβ S) R))
  have h₁ : mixed α β Finset.univ = α := by ext i : 1; simp [mixed]
  have h₂ : mixed α β ∅ = β := by ext i : 1; simp [mixed]
  rwa [value,value,h₁,h₂] at h

end RegularCapacity.Hybrids
end
