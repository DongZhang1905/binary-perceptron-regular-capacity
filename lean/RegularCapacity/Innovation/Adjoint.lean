import RegularCapacity.Stochastic.Block
import MathFin.Probability.Brownian.Ito.Filtered.CommonIntegral
import MathFin.Probability.Brownian.Ito.Filtered.CommonProcessIsometry

/-!
# Projecting onto stochastic integrals for an enlarged Brownian filtration
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Innovation

open MeasureTheory Filter Topology Set
open ProbabilityTheory Predictable
open MathFin.FilteredIto.CommonPredictable MathFin.FilteredIto.CommonIntegral
open MathFin.FilteredIto.CommonL2 MathFin.FilteredIto.CommonProcessGeneral
open scoped InnerProductSpace
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {F : Filtration NNReal m} {X : NNReal → Ω → ℝ} {s t : NNReal} {A : Set Ω}
variable (B : IsFilteredPreBrownian X F μ)

abbrev J : Space μ F 1 →L[ℝ] Lp ℝ 2 μ := itoIntegralCLMT B 1

def fit : Lp ℝ 2 μ →L[ℝ] Space μ F 1 := ContinuousLinearMap.adjoint (J B)

theorem inner (D : Lp ℝ 2 μ) (g : Space μ F 1) :
    ⟪fit B D,g⟫_ℝ = ⟪D,J B g⟫_ℝ := ContinuousLinearMap.adjoint_inner_left _ _ _

theorem norm (g : Space μ F 1) : ‖J B g‖ = ‖g‖ := itoIntegralCLMT_norm B 1 g

theorem scalar (f g : Space μ F 1) : ⟪J B f,J B g⟫_ℝ = ⟪f,g⟫_ℝ := by
  let K : Space μ F 1 →ₗᵢ[ℝ] Lp ℝ 2 μ := ⟨(J B).toLinearMap,norm B⟩
  exact K.inner_map_map f g

theorem norm_fit (D : Lp ℝ 2 μ) : ‖fit B D‖ ≤ ‖D‖ := by
  have hn := (le_abs_self _).trans (abs_real_inner_le_norm D (J B (fit B D)))
  rw [← inner,norm,real_inner_self_eq_norm_sq] at hn
  nlinarith only [hn,norm_nonneg (fit B D),norm_nonneg D]

theorem orthogonal (D : Lp ℝ 2 μ) (g : Space μ F 1) :
    ⟪D-J B (fit B D),J B g⟫_ℝ = 0 := by
  rw [inner_sub_left,scalar,inner,sub_self]

theorem step (hs : s ≤ t) (ht : t ≤ 1) (ha : MeasurableSet[F s] A) :
    ⇑(J B (block μ hs ht ha)) =ᵐ[μ] A.indicator (fun ω => X t ω - X s ω) := by
  unfold J block
  rw [itoIntegralCLMT_simpleAssembly]
  exact (MemLp.coeFn_toLp _).trans (EventuallyEq.of_eq
    (itoSimple_iocSPT F B.measurable_eval hs ht ha))

theorem terminal (g : Space μ F 1) : AEStronglyMeasurable[F 1] (J B g) μ := by
  have hm := itoProcessCLM_aeStronglyMeasurable B 1 1 B.measurable_eval g
  rw [itoProcessCLM_terminal_eq] at hm
  exact hm

theorem centered (g : Space μ F 1) :
    μ[⇑(J B g) | F 0] =ᵐ[μ] (fun _ => (0:ℝ)) := by
  have hm := itoIntegralProcessGen_isMartingale B 1 B.measurable_eval g
    (show (0:NNReal) ≤ 1 by norm_num)
  have he := itoProcessCLM_norm_sq B (show (0:NNReal) ≤ 1 by norm_num) B.measurable_eval g
  rw [Ioc_self,empty_prod,setIntegral_empty,sq_eq_zero_iff,norm_eq_zero] at he
  rw [itoProcessCLM_terminal_eq,he] at hm
  exact hm.trans (Lp.coeFn_zero ℝ 2 μ)

end RegularCapacity.Innovation
end
