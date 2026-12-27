import RegularCapacity.Stochastic.Representation
import MathFin.Probability.Brownian.Girsanov.SimpleDoleansExponential

/-!
# A bounded predictable multiplier on a single time cell
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.StochasticTail

open MeasureTheory Filter Topology Set
open ProbabilityTheory Stochastic Predictable
open MathFin MathFin.ItoIntegralCLM MathFin.FilteredIto.CommonPredictable
open MathFin.FilteredIto.CommonL2
open Real (exp)
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : NNReal → Ω → ℝ} (H : IsPreBrownianReal B μ)
  {f g : Integrand H} {s t u : NNReal} {c : Ω → ℝ} {r : ℝ}

theorem cell (hs : s ≤ t) (ht : t ≤ 1) (hc : Measurable[past H s] c)
    (hb : ∀ ω, |c ω| ≤ 1) :
    ∃ U : Integrand H,
      (∀ᵐ z ∂ν H, U z = (Ioc s t).indicator (fun _ => c z.2) z.1) ∧
      (∀ᵐ ω ∂μ, ito H U ω = c ω * (path H t ω - path H s ω)) := by
  let V : SimpleProcess ℝ (past H) := {
    valueBot := 0
    value := Finsupp.single (s,t) c
    le_of_mem_support_value := by
      intro p hp
      obtain rfl : p = (s,t) := Finset.mem_singleton.mp (Finsupp.support_single_subset hp)
      exact hs
    measurable_valueBot := measurable_const
    measurable_value' := by
      intro p hp
      obtain rfl : p = (s,t) := Finset.mem_singleton.mp (Finsupp.support_single_subset hp)
      rw [Finsupp.single_eq_same]
      exact hc
    bounded_valueBot := ⟨0,fun _ => le_of_eq norm_zero⟩
    bounded_value := by
      refine ⟨1,?_⟩
      intro p hp ω
      obtain rfl : p = (s,t) := Finset.mem_singleton.mp (Finsupp.support_single_subset hp)
      rw [Finsupp.single_eq_same,Real.norm_eq_abs]
      exact hb ω }
  have hv : V ∈ TBoundedSP 1 (past H) := by
    intro p hp
    change p ∈ (Finsupp.single (s,t) c).support at hp
    obtain rfl : p = (s,t) := Finset.mem_singleton.mp (Finsupp.support_single_subset hp)
    exact ht
  let W : TBoundedSP 1 (past H) := ⟨V,hv⟩
  refine ⟨simpleAssemblyT 1 (past H) W,?_,?_⟩
  · apply (MemLp.coeFn_toLp (memLp_uncurry_trimMeasureT (μ := μ) 1 (past H) V)).trans
    refine Eventually.of_forall fun z => ?_
    change V z.1 z.2 = _
    rw [SimpleProcess.apply_eq]
    simp only [V,Pi.zero_apply]
    rw [Finsupp.sum_single_index (by simp)]
    simp
  · unfold ito
    rw [itoIntegralCLM_simpleAssemblyHorizon]
    apply (MemLp.coeFn_toLp _).trans
    refine Eventually.of_forall fun ω => ?_
    change itoSimple H.measurable_mk V ω = _
    simp only [itoSimple,V]
    rw [Finsupp.sum_single_index (by simp)]

end RegularCapacity.StochasticTail
end

/-!
# Step functions are constant between finitely many deterministic breakpoints
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.StochasticTail

open MeasureTheory Filter Topology Set
open ProbabilityTheory Stochastic Predictable
open MathFin MathFin.ItoIntegralCLM MathFin.FilteredIto.CommonPredictable
open MathFin.FilteredIto.CommonL2
open Real (exp)
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : NNReal → Ω → ℝ} (H : IsPreBrownianReal B μ)
  {f g : Integrand H} {s t u : NNReal} {c : Ω → ℝ} {r : ℝ}

def Pieces (K : Finset NNReal) (f : Integrand H) : Prop :=
  ∀ s t : NNReal, s ≤ t → (∀ x ∈ K, x ≤ s ∨ t ≤ x) →
    ∃ c : Ω → ℝ, Measurable[past H s] c ∧
      ∀ᵐ z ∂ν H, z.1 ∈ Ioc s t → f z = c z.2

theorem span (hf : f ∈ Submodule.span ℝ (rectangleIndicators (μ := μ) 1 (past H))) :
    ∃ K, Pieces H K f := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,b,hab,hb,A,ha,rfl⟩ := hx
    refine ⟨{a,b},?_⟩
    intro s t _ hk
    have hu := hk a (by simp)
    have hv := hk b (by simp)
    have he := block_eq (μ := μ) hab hb ha
    by_cases hin : a ≤ s ∧ t ≤ b
    · refine ⟨A.indicator (fun _ => (1:ℝ)),
        measurable_const.indicator ((past H).mono hin.1 _ ha),?_⟩
      filter_upwards [he] with z hz
      intro hw
      have h : z.1 ∈ Ioc a b := ⟨hin.1.trans_lt hw.1,hw.2.trans hin.2⟩
      rw [show (simpleAssemblyT (μ := μ) 1 (past H) (iocSPT (past H) hab hb ha))
        z = _ from hz]
      by_cases hA : z.2 ∈ A <;> simp [h,hA]
    · refine ⟨fun _ => 0,measurable_const,?_⟩
      filter_upwards [he] with z hz
      intro hw
      have h : z.1 ∉ Ioc a b := by
        intro hp
        exact hin ⟨hu.resolve_right (not_le.mpr (hp.1.trans_le hw.2)),
          hv.resolve_left (not_le.mpr (hw.1.trans_le hp.2))⟩
      exact hz.trans (indicator_of_notMem (show z ∉ Ioc a b ×ˢ A from fun k => h k.1) _)
  | zero =>
    refine ⟨∅,fun s t _ _ => ⟨fun _ => 0,measurable_const,?_⟩⟩
    filter_upwards [Lp.coeFn_zero ℝ 2 (ν H)] with z hz _ using hz
  | add f g _ _ hf hg =>
    obtain ⟨K,hK⟩ := hf
    obtain ⟨L,hL⟩ := hg
    refine ⟨K ∪ L,?_⟩
    intro s t hst hk
    obtain ⟨c,hc,he⟩ := hK s t hst (fun x h => hk x (Finset.mem_union_left _ h))
    obtain ⟨d,hd,he'⟩ := hL s t hst (fun x h => hk x (Finset.mem_union_right _ h))
    refine ⟨fun ω => c ω + d ω,hc.add hd,?_⟩
    filter_upwards [Lp.coeFn_add f g,he,he'] with z hz h h' hw
    rw [hz,Pi.add_apply,h hw,h' hw]
  | smul a f _ hf =>
    obtain ⟨K,hK⟩ := hf
    refine ⟨K,?_⟩
    intro s t hst hk
    obtain ⟨c,hc,he⟩ := hK s t hst hk
    refine ⟨fun ω => a*c ω,measurable_const.mul hc,?_⟩
    filter_upwards [Lp.coeFn_smul a f,he] with z hz h hw
    rw [hz,Pi.smul_apply,h hw,smul_eq_mul]

theorem dense : Dense {f : Integrand H | ∃ K, Pieces H K f} :=
  (dense_span_rectangleIndicators (μ := μ) 1 (past H)).mono fun _ hf => span H hf

end RegularCapacity.StochasticTail
end
