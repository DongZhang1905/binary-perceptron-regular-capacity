import RegularCapacity.StochasticTail.Step
import RegularCapacity.Ito.Second

/-!
# Uniform tail estimate for the integral of a predictable volatility in the unit interval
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

theorem majorant_integral {M : NNReal → Ω → ℝ} (hm : Majorant H r 1 g M) :
    Integrable (fun ω => exp (r * ito H g ω)) μ ∧
    (∫ ω, exp (r * ito H g ω) ∂μ) ≤ exp (r^2/2) := by
  have he : (∫ ω, M 1 ω ∂μ) = 1 := by
    have h := hm.mg.setIntegral_eq (i := 0) (j := 1) zero_le_one MeasurableSet.univ
    rw [setIntegral_univ,setIntegral_univ] at h
    rw [← h]
    simp [hm.initial]
  have hi := (hm.mg.integrable 1).mul_const (exp (r^2/2))
  have ha : (fun ω => exp (r * ito H g ω)) ≤ᵐ[μ] fun ω => M 1 ω * exp (r^2/2) := by
    filter_upwards [hm.bound] with ω hw
    simp only [NNReal.coe_one,mul_one] at hw
    have h := mul_le_mul_of_nonneg_right hw (Real.exp_pos (r^2/2)).le
    rw [← Real.exp_add,sub_add_cancel] at h
    exact h
  have hz : 0 ≤ᵐ[μ] (fun ω => exp (r * ito H g ω)) := .of_forall fun _ => (Real.exp_pos _).le
  refine ⟨hi.mono_nonneg (Real.continuous_exp.comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable (ito H g)).const_mul r)) hz ha,
    (integral_mono_of_nonneg hz hi ha).trans_eq ?_⟩
  rw [integral_mul_const,he,one_mul]

omit [IsProbabilityMeasure μ] in
theorem contraction (hf : ∀ᵐ z ∂ν H, f z ∈ Icc (0:ℝ) 1) {U : Integrand H}
    (hu : ∀ᵐ z ∂ν H, U z = clip (g z)) : dist U f ≤ dist g f := by
  rw [dist_eq_norm,dist_eq_norm]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [hf,hu,Lp.coeFn_sub U f,Lp.coeFn_sub g f] with z h h' ha hb
  rw [ha,hb,Pi.sub_apply,Pi.sub_apply,h',Real.norm_eq_abs,Real.norm_eq_abs,clip]
  rcases h with ⟨h0,h1⟩
  rcases le_or_gt (g z) 0 with hg|hg
  · rw [max_eq_right hg,min_eq_left zero_le_one,abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]
    linarith
  rw [max_eq_left hg.le]
  rcases le_or_gt (g z) 1 with h2|h2
  · rw [min_eq_left h2]
  rw [min_eq_right h2.le,abs_of_nonneg (by linarith),abs_of_nonneg (by linarith)]
  linarith

theorem approximation (hf : ∀ᵐ z ∂ν H, f z ∈ Icc (0:ℝ) 1) (r : ℝ) :
    ∃ U : ℕ → Integrand H, (∀ i, ∃ M, Majorant H r 1 (U i) M) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun i => ito H (U i) ω) atTop (𝓝 (ito H f ω)) := by
  have hc : f ∈ closure {g : Integrand H | ∃ M, Majorant H r 1 g M} := by
    refine Metric.mem_closure_iff.mpr fun ε hε => ?_
    obtain ⟨g,hg,h⟩ := Metric.mem_closure_iff.mp (dense H f) ε hε
    obtain ⟨U,hu,hm⟩ := for_step H r hg
    exact ⟨U,hm,by rw [dist_comm] at h; rw [dist_comm]; exact (contraction H hf hu).trans_lt h⟩
  obtain ⟨V,hV,h⟩ := mem_closure_iff_seq_limit.mp hc
  obtain ⟨j,_,hj⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((ito H).continuous.continuousAt.tendsto.comp h)).exists_seq_tendsto_ae
  exact ⟨fun i => V (j i),fun i => hV _,hj⟩

end RegularCapacity.StochasticTail
end

/-!
# Passing the exponential bound to the full integral by Fatou's lemma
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

theorem half (x : ℝ) : exp (x/2) ^ 2 = exp x := by
  rw [sq,← Real.exp_add,add_halves]

theorem moment (hf : ∀ᵐ z ∂ν H, f z ∈ Icc (0:ℝ) 1) (r : ℝ) :
    Integrable (fun ω => exp (r * ito H f ω)) μ ∧
    (∫ ω, exp (r * ito H f ω) ∂μ) ≤ exp (r^2/2) := by
  obtain ⟨U,hu,ha⟩ := approximation H hf r
  let A := fun (g : Integrand H) (ω : Ω) => exp (r * ito H g ω / 2)
  have hm : ∀ i, Integrable (fun ω => exp (r * ito H (U i) ω)) μ ∧
      (∫ ω, exp (r * ito H (U i) ω) ∂μ) ≤ exp (r^2/2) := by
    intro i
    obtain ⟨M,hM⟩ := hu i
    exact majorant_integral H hM
  have hi : ∀ i, MemLp (A (U i)) 2 μ := by
    intro i
    have hm' : AEStronglyMeasurable (A (U i)) μ := by
      exact (show Continuous (fun x : ℝ => exp (r*x/2)) by fun_prop).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable (ito H (U i)))
    apply (memLp_two_iff_integrable_sq hm').mpr
    simpa only [A,half] using (hm i).1
  have hb : ∀ i, Step.second μ (A (U i)) ≤ exp (r^2/2) := by
    intro i
    simpa only [Step.second,A,half] using (hm i).2
  have hl : ∀ᵐ ω ∂μ, Tendsto (fun i => A (U i) ω) atTop (𝓝 (A f ω)) := by
    filter_upwards [ha] with ω h
    exact ((h.const_mul r).div_const 2).rexp
  obtain ⟨he,hh⟩ := Ito.fatou hi hb hl
  simpa only [Step.second,A,half] using And.intro he.integrable_sq hh

theorem subgaussian (hf : ∀ᵐ z ∂ν H, f z ∈ Icc (0:ℝ) 1) :
    HasSubgaussianMGF (⇑(ito H f)) 1 μ := by
  refine ⟨fun r => (moment H hf r).1,?_⟩
  intro r
  simpa only [mgf,NNReal.coe_one,one_mul] using (moment H hf r).2

end RegularCapacity.StochasticTail
end
