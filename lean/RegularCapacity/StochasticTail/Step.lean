import RegularCapacity.StochasticTail.Cell

/-!
# A martingale majorant stable under adding one adapted cell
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

structure Majorant (r : ℝ) (s : NNReal) (g : Integrand H) (M : NNReal → Ω → ℝ) : Prop where
  mg : Martingale M (past H) μ
  initial : ∀ ω, M 0 ω = 1
  frozen : ∀ v ω, s ≤ v → M v ω = M s ω
  bound : ∀ᵐ ω ∂μ, exp (r * ito H g ω - r^2 * (s:ℝ) / 2) ≤ M s ω

theorem start (r : ℝ) : Majorant H r 0 0 (fun _ _ => 1) := by
  refine ⟨martingale_const (past H) μ _,fun _ => rfl,fun _ _ _ => rfl,?_⟩
  rw [map_zero]
  simp

variable {M : NNReal → Ω → ℝ}

theorem step (hm : Majorant H r s g M) (hs : s ≤ t) (ht : t ≤ 1)
    (hc : Measurable[past H s] c) (hb : ∀ ω, |c ω| ≤ 1) :
    ∃ U : Integrand H,
      (∀ᵐ z ∂ν H, U z = (Ioc s t).indicator (fun _ => c z.2) z.1) ∧
      ∃ N, Majorant H r t (g+U) N := by
  obtain ⟨U,he,hw⟩ := cell H hs ht hc hb
  let d : Ω → ℝ := fun ω => r*c ω
  have hd : StronglyMeasurable[past H s] d := (measurable_const.mul hc).stronglyMeasurable
  have hb' : ∀ ω, |d ω| ≤ |r| := by
    intro ω
    unfold d
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg r) (hb ω)
  let : IsFilteredPreBrownian (path H) (past H) μ :=
    (motionPath H).isFilteredPreBrownian H.measurable_mk
  refine ⟨U,he,fun v ω => M v ω * cellExp (X := path H) s t d v ω,
    mul_cellExp_isMartingale (X := path H) hm.mg hm.frozen hs hd hb',?_,?_,?_⟩
  · intro ω
    rw [hm.initial,cellExp_of_le_left hs (show 0 ≤ s from bot_le),one_mul]
  · intro v ω hv
    rw [hm.frozen _ _ (hs.trans hv),hm.frozen t _ hs,cellExp_of_ge_right hs hv,
      cellExp_of_ge_right hs le_rfl]
  · rw [map_add]
    filter_upwards [hm.bound,hw,Lp.coeFn_add (ito H g) (ito H U)] with ω h h' h''
    rw [h'',Pi.add_apply,h',hm.frozen t ω hs,cellExp_of_ge_right hs le_rfl]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le)
    rw [← Real.exp_add,Real.exp_le_exp]
    have he' : d ω ^ 2 ≤ r ^ 2 := sq_le_sq.mpr (hb' ω)
    have hst : (s:ℝ) ≤ (t:ℝ) := hs
    have hle := mul_le_mul_of_nonneg_right he' (sub_nonneg.mpr hst)
    unfold d at *
    linarith only [hle]

end RegularCapacity.StochasticTail
end

/-!
# Assembling a uniform exponential majorant on any finite subdivision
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

def clip (x : ℝ) := min (max x 0) 1

theorem clip_abs (x : ℝ) : |clip x| ≤ 1 := by
  unfold clip
  rw [abs_of_nonneg (le_min (le_max_right _ _) zero_le_one)]
  exact min_le_right _ _

def Local (K : Finset NNReal) (s t : NNReal) (f : Integrand H) : Prop :=
  ∀ a b : NNReal, s ≤ a → a ≤ b → b ≤ t → (∀ x ∈ K, x ≤ a ∨ b ≤ x) →
    ∃ c : Ω → ℝ, Measurable[past H a] c ∧ ∀ᵐ z ∂ν H, z.1 ∈ Ioc a b → f z = c z.2

variable {M : NNReal → Ω → ℝ}

theorem extend (K : Finset NNReal) (hf : Local H K s t f)
    (hs : s ≤ t) (ht : t ≤ 1) (hm : Majorant H r s g M) :
    ∃ U : Integrand H,
      (∀ᵐ z ∂ν H, U z = (Ioc s t).indicator (fun _ => clip (f z)) z.1) ∧
      ∃ N, Majorant H r t (g+U) N := by
  induction K using Finset.induction_on generalizing s t g M with
  | empty =>
    obtain ⟨c,hc,he⟩ := hf s t le_rfl hs le_rfl (by simp)
    have hd : Measurable[past H s] (fun ω => clip (c ω)) :=
      (hc.max measurable_const).min measurable_const
    obtain ⟨U,hu,hn⟩ := step H hm hs ht hd (fun _ => clip_abs _)
    refine ⟨U,?_,hn⟩
    filter_upwards [he,hu] with z hz hw
    by_cases h : z.1 ∈ Ioc s t
    · simp only [hw,indicator_of_mem h,hz h]
    rw [hw,indicator_of_notMem h,indicator_of_notMem h]
  | @insert u K hu ih =>
    rcases le_or_gt u s with h|h
    · exact ih (fun a b hsa hab hbt hk => hf a b hsa hab hbt
        ((Finset.forall_mem_insert _ _ _).mpr ⟨Or.inl (h.trans hsa),hk⟩)) hs ht hm
    rcases le_or_gt t u with h'|h'
    · exact ih (fun a b hsa hab hbt hk => hf a b hsa hab hbt
        ((Finset.forall_mem_insert _ _ _).mpr ⟨Or.inr (hbt.trans h'),hk⟩)) hs ht hm
    have hL : Local H K s u f := fun a b hsa hab hbu hk =>
      hf a b hsa hab (hbu.trans h'.le) ((Finset.forall_mem_insert _ _ _).mpr ⟨Or.inr hbu,hk⟩)
    have hR : Local H K u t f := fun a b hua hab hbt hk =>
      hf a b (h.le.trans hua) hab hbt ((Finset.forall_mem_insert _ _ _).mpr ⟨Or.inl hua,hk⟩)
    obtain ⟨U,hU,N,hN⟩ := ih hL h.le (h'.le.trans ht) hm
    obtain ⟨V,hV,O,hO⟩ := ih hR h'.le ht hN
    refine ⟨U+V,?_,O,by rw [← add_assoc]; exact hO⟩
    filter_upwards [hU,hV,Lp.coeFn_add U V] with z h1 h2 h3
    rw [h3,Pi.add_apply,h1,h2,← Ioc_union_Ioc_eq_Ioc h.le h'.le,
      indicator_union_of_disjoint (Ioc_disjoint_Ioc_of_le le_rfl)]

theorem for_step (r : ℝ) (hf : ∃ K, Pieces H K f) :
    ∃ U : Integrand H, (∀ᵐ z ∂ν H, U z = clip (f z)) ∧ ∃ M, Majorant H r 1 U M := by
  obtain ⟨K,hK⟩ := hf
  have h : Local H K 0 1 f := fun a b _ hab _ => hK a b hab
  obtain ⟨U,hu,M,hm⟩ := extend H K h zero_le_one le_rfl (start H r)
  refine ⟨U,?_,M,by simpa only [zero_add] using hm⟩
  filter_upwards [hu,ae_fst_mem_Ioc_trimMeasureT (μ := μ) 1 (past H)] with z hz hx
  exact hz.trans (indicator_of_mem hx _)

end RegularCapacity.StochasticTail
end
