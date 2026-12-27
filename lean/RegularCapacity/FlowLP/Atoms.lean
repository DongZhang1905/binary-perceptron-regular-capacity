import RegularCapacity.Sampling.Tape
import RegularCapacity.Sampling.UniformDraw

/-!
# Finite masses and pullback to the independent Gaussian seed
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.FlowLP

open MeasureTheory Filter Topology Set
open ProbabilityTheory
open Smoothing (normal)
open scoped Real
variable {Ω ι κ : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [MeasurableSpace ι] [MeasurableSingletonClass ι] [DecidableEq ι]
  [MeasurableSpace κ] [MeasurableSingletonClass κ] [DecidableEq κ]
  {X Y : Ω → ι} {B : Ω → κ}

def mass (μ : Measure Ω) (X : Ω → ι) (i : ι) := μ.real {ω | X ω = i}

def mark (X : Ω → ι) (i : ι) (ω : Ω) : ℝ := if X ω = i then 1 else 0

omit [MeasurableSpace Ω] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem mark_eq (X : Ω → ι) (i : ι) :
    mark X i = {ω | X ω = i}.indicator (fun _ => (1:ℝ)) := by
  funext ω
  by_cases h : X ω = i <;> simp [mark,h]

theorem measurable_mark (hx : Measurable X) (i : ι) : Measurable (mark X i) := by
  rw [mark_eq]
  exact measurable_const.indicator (hx (measurableSet_singleton _))

omit [IsProbabilityMeasure μ] in
theorem integral_mark (hx : Measurable X) (i : ι) :
    (∫ ω, mark X i ω ∂μ) = mass μ X i := by
  rw [mark_eq,integral_indicator (show MeasurableSet {ω | X ω = i} from
    hx (measurableSet_singleton i)),setIntegral_const,
    smul_eq_mul,mul_one]
  rfl

theorem int_mark (hx : Measurable X) (i : ι) : Integrable (mark X i) μ := by
  rw [mark_eq]
  exact (integrable_const _).indicator (hx (measurableSet_singleton i))

variable [Fintype ι]

omit [MeasurableSpace Ω] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem unfold_sum (X : Ω → ι) (f : ι → ℝ) :
    (fun ω => f (X ω)) = fun ω => ∑ i, mark X i ω*f i := by
  funext ω
  simp only [mark,ite_mul,one_mul,zero_mul]
  simp

theorem expectation (hx : Measurable X) (f : ι → ℝ) :
    (∫ ω, f (X ω) ∂μ) = ∑ i, mass μ X i * f i := by
  rw [unfold_sum X f,integral_finsetSum _ (fun i _ => (int_mark hx i).mul_const (f i))]
  simp only [integral_mul_const,integral_mark hx]

theorem int_finite (hx : Measurable X) (f : ι → ℝ) : Integrable (fun ω => f (X ω)) μ := by
  rw [unfold_sum X f]
  exact integrable_finsetSum _ fun i _ => (int_mark hx i).mul_const _

omit [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem ae_positive (X : Ω → ι) : ∀ᵐ ω ∂μ, 0 < mass μ X (X ω) := by
  have h (i : ι) : ∀ᵐ ω ∂μ, X ω = i → 0 < mass μ X i := by
    by_cases hp : 0 < mass μ X i
    · exact ae_of_all _ fun _ _ => hp
    have hz : μ {ω | X ω = i} = 0 := by
      have he : mass μ X i = 0 := le_antisymm (le_of_not_gt hp) measureReal_nonneg
      exact (ENNReal.toReal_eq_zero_iff _).mp he |>.resolve_right (measure_ne_top _ _)
    filter_upwards [ae_iff.mpr (show μ {ω | ¬ X ω ≠ i} = 0 by simpa using hz)] with ω hω
    exact fun h => (hω h).elim
  filter_upwards [ae_all_iff.mpr h] with ω hω
  exact hω _ rfl

theorem normalized (hx : Measurable X) : ∑ i, mass μ X i = 1 := by
  simpa using (expectation (μ := μ) hx (fun _ => 1)).symm

omit [MeasurableSpace Ω] [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] in
theorem mark_pair (X : Ω → ι) (B : Ω → κ) (x : ι) (a : κ) (ω : Ω) :
    mark (fun ω => (X ω,B ω)) (x,a) ω = mark X x ω * mark B a ω := by
  by_cases h : X ω = x <;> simp [mark,h]

omit [Fintype ι] in
theorem independent (hx : Measurable X) (hb : Measurable B)
    (hi : IndepFun X B μ) (i : ι) (a : κ) :
    mass μ (fun ω => (X ω,B ω)) (i,a) = mass μ X i * mass μ B a := by
  rw [← integral_mark (hx.prodMk hb),← integral_mark hx,← integral_mark hb]
  simp only [mark_pair]
  exact (hi.comp (measurable_mark measurable_id i) (measurable_mark measurable_id a)).integral_mul_eq_mul_integral
    (int_mark hx i).aestronglyMeasurable (int_mark hb a).aestronglyMeasurable

end RegularCapacity.FlowLP
end

/-!
# Realizing finite transition probabilities, including zero-mass conditioning events
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.FlowLP

open MeasureTheory Filter Topology Set
open ProbabilityTheory
open Smoothing (normal)
variable {ι : Type} [Fintype ι] [MeasurableSpace ι] [StandardBorelSpace ι] [Nonempty ι]

theorem draw (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1) :
    ∃ f : ℝ → ι, Measurable f ∧ ∀ i, mass normal f i = p i := by
  let ρ := Measure.sum fun i => ENNReal.ofReal (p i) • Measure.dirac i
  have hρ : IsProbabilityMeasure ρ := by
    constructor
    rw [Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
    simp only [smul_apply,Measure.dirac_apply_of_mem (mem_univ _),
      smul_eq_mul,mul_one,← ENNReal.ofReal_sum_of_nonneg (fun i _ => hp i),ht,ENNReal.ofReal_one]
  obtain ⟨f,hf,he⟩ := ρ.exists_measurable_map_eq
  let g := f ∘ Sampling.draw
  have hg : MeasurePreserving g normal ρ := (show MeasurePreserving f volume ρ from
    ⟨hf,he⟩).comp Sampling.draw_law
  refine ⟨g,hg.measurable,fun i => ?_⟩
  have hi : ρ {i} = ENNReal.ofReal (p i) := by
    rw [Measure.sum_apply _ (measurableSet_singleton _),tsum_fintype,Finset.sum_eq_single i]
    · simp
    · intro j _ h
      simp [h]
    simp
  rw [mass,show {x | g x = i} = g ⁻¹' {i} from rfl,hg.measureReal_preimage
    (measurableSet_singleton _).nullMeasurableSet,measureReal_def,hi,ENNReal.toReal_ofReal (hp i)]

theorem split (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) {r : ℝ} (ht : ∑ i, p i = r) :
    ∃ f : ℝ → ι, Measurable f ∧ ∀ i, r * mass normal f i = p i := by
  have hr : 0 ≤ r := ht ▸ Finset.sum_nonneg fun i _ => hp i
  rcases hr.eq_or_lt with h|h
  · refine ⟨fun _ => Classical.arbitrary ι, measurable_const, fun i => ?_⟩
    have hu := (Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i)).trans_eq ht
    rw [← h,zero_mul]
    exact le_antisymm (hp i) (hu.trans_eq h.symm)
  obtain ⟨f,hf,he⟩ := draw (fun i => p i/r) (fun _ => div_nonneg (hp _) h.le)
    (by rw [← Finset.sum_div,ht,div_self h.ne'])
  exact ⟨f,hf,fun i => by rw [he,mul_div_cancel₀ _ h.ne']⟩

end RegularCapacity.FlowLP
end

/-!
# Triple tables, marginals and finite expectations
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.FlowLP

open MeasureTheory Filter Topology Set
open ProbabilityTheory
open Smoothing (normal)
open scoped Real
variable {Ω ι κ : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] [DecidableEq ι]
  [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] [DecidableEq κ]
  {X Y : Ω → ι} {B : Ω → κ}

abbrev Table (ι κ : Type) := ι → κ → ι → ℝ

def joint (μ : Measure Ω) (X : Ω → ι) (B : Ω → κ) (Y : Ω → ι) : Table ι κ :=
  fun x a y => mass μ (fun ω => (X ω,B ω,Y ω)) (x,a,y)

def pay (w : Table ι κ) (f : ι → κ → ι → ℝ) :=
  ∑ x, ∑ a, ∑ y, w x a y * f x a y

omit [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] [DecidableEq ι]
    [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] [DecidableEq κ] in
theorem joint_nonneg (μ : Measure Ω) (X : Ω → ι) (B : Ω → κ) (Y : Ω → ι) (x : ι) (a : κ) (y : ι) :
    0 ≤ joint μ X B Y x a y := measureReal_nonneg

theorem mean (hx : Measurable X) (hb : Measurable B) (hy : Measurable Y)
    (f : ι → κ → ι → ℝ) :
    (∫ ω, f (X ω) (B ω) (Y ω) ∂μ) = pay (joint μ X B Y) f := by
  have h := expectation (μ := μ) (hx.prodMk (hb.prodMk hy))
    (fun u => f u.1 u.2.1 u.2.2)
  simpa only [Fintype.sum_prod_type,pay,joint] using h

theorem right (hx : Measurable X) (hb : Measurable B) (hy : Measurable Y) (y : ι) :
    ∑ x, ∑ a, joint μ X B Y x a y = mass μ Y y := by
  have h := mean (μ := μ) hx hb hy (fun _ _ j => if j = y then 1 else 0)
  rw [← integral_mark hy]
  simpa [pay,mark] using h.symm

theorem left (hx : Measurable X) (hb : Measurable B) (hy : Measurable Y)
    (hi : IndepFun X B μ) (x : ι) (a : κ) :
    ∑ y, joint μ X B Y x a y = mass μ X x * mass μ B a := by
  rw [← independent hx hb hi,← integral_mark (hx.prodMk hb)]
  have h := mean (μ := μ) hx hb hy
    (fun i b _ => if i = x then if b = a then 1 else 0 else 0)
  simpa [mark,ite_and,pay,apply_ite] using h.symm

omit [IsProbabilityMeasure μ] [Fintype κ] [DecidableEq κ] in
theorem change {ν : Measure ℝ} {G : Ω → ℝ}
    (hg : MeasurePreserving G μ ν) {D : ℝ → κ} (hd : Measurable D) (a : κ) :
    mass μ (D ∘ G) a = mass ν D a :=
  hg.measureReal_preimage ((hd (measurableSet_singleton a)).nullMeasurableSet)

end RegularCapacity.FlowLP
end
