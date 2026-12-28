import RegularCapacity.Physical.Axis

/-!
# The graph of time substitution is closed in predictable L²
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Physical

open MeasureTheory Filter Topology Set
open ProbabilityTheory Predictable Columns
open MathFin.FilteredIto.CommonPredictable MathFin.FilteredIto.CommonIntegral
open MathFin.FilteredIto.CommonL2 MathFin.FilteredIto.CommonProcessGeneral
open MathFin.ItoIntegralL2 hiding timeMeasure
open scoped InnerProductSpace
open Innovation (J)
open ScalarClock (timeMeasure)
open Smoothing (normal)
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filtration NNReal mΩ} {W : NNReal → Ω → ℝ} {s t : NNReal}
  {a b : ℝ} {f : Space μ F 1}
open Noise (head)
variable {V : NNReal → Ω → ℝ} {H : IsPreBrownianReal V μ} {B : IsFilteredPreBrownian W F μ}
  {C : Warp.Clock} {D : Lp ℝ 2 μ} {x y : ℝ} {u v : NNReal}
open Stochastic (Integrand ito)
open RegularCapacity.Positive (natural)
open scoped Classical
variable {I : Filtration NNReal mΩ} {g g' : Space μ F 1} {k k' : Space μ I 1}
  {R : NNReal × Ω → Prop}

theorem slice {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Filtration NNReal mΩ}
    {R : NNReal × Ω → Prop} (he : ∀ᵐ z ∂domain μ F 1, R z) :
    ∀ᵐ r ∂timeMeasure, ∀ᵐ ω ∂μ, R (r.toNNReal,ω) := by
  rw [ScalarClock.timeMeasure,← Carry.time_law,measurableEmbedding_nnrealCoe.ae_map_iff]
  simp only [Real.toNNReal_coe]
  exact Measure.ae_ae_of_ae_prod (ae_of_ae_trim F.predictable_le_prod he)

def Pull (C : Warp.Clock) (k : Space μ I 1) (g : Space μ F 1) : Prop :=
  ∀ᵐ t ∂timeMeasure, ∀ᵐ ω ∂μ,
    g (t.toNNReal,ω) = √(C.d t) * k ((C.time t).toNNReal,ω)

namespace Pull

theorem zero (μ : Measure Ω) [IsProbabilityMeasure μ] (I F : Filtration NNReal mΩ)
    (C : Warp.Clock) : Pull C (0 : Space μ I 1) (0 : Space μ F 1) := by
  filter_upwards [slice (Lp.coeFn_zero ℝ 2 (domain μ F 1)),
    C.pull (slice (Lp.coeFn_zero ℝ 2 (domain μ I 1)))] with t ht hu
  rcases (C.nonneg t).eq_or_lt with h|h
  · filter_upwards [ht] with ω hw
    simp only [hw,Pi.zero_apply,← h,Real.sqrt_zero,zero_mul]
  filter_upwards [ht,hu h] with ω hw hx
  simp only [hw,hx,Pi.zero_apply,mul_zero]

theorem add (h : Pull C k g) (h' : Pull C k' g') :
    Pull C (k+k') (g+g') := by
  filter_upwards [h,h',slice (Lp.coeFn_add g g'),C.pull (slice (Lp.coeFn_add k k'))]
    with t ht ht' hu hv
  rcases (C.nonneg t).eq_or_lt with he|he
  · filter_upwards [ht,ht',hu] with ω hw hw' hx
    simp only [hx,Pi.add_apply,hw,hw',← he,Real.sqrt_zero,zero_mul,add_zero]
  filter_upwards [ht,ht',hu,hv he] with ω hw hw' hx hy
  simp only [hx,hy,Pi.add_apply,hw,hw',mul_add]

theorem smul (r : ℝ) (h : Pull C k g) :
    Pull C (r • k) (r • g) := by
  filter_upwards [h,slice (Lp.coeFn_smul r g),C.pull (slice (Lp.coeFn_smul r k))]
    with t ht hu hv
  rcases (C.nonneg t).eq_or_lt with he|he
  · filter_upwards [ht,hu] with ω hw hx
    simp [hx,hw,← he]
  filter_upwards [ht,hu,hv he] with ω hw hx hy
  simp only [hx,hy,Pi.smul_apply,smul_eq_mul,hw,mul_left_comm]

theorem limit {u : ℕ → Space μ I 1} {v : ℕ → Space μ F 1}
    (hu : Tendsto u atTop (𝓝 k)) (hv : Tendsto v atTop (𝓝 g))
    (he : ∀ n, Pull C (u n) (v n)) : Pull C k g := by
  obtain ⟨r,hr,ha⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  obtain ⟨p,hp,hb⟩ := (tendstoInMeasure_of_tendsto_Lp
    (hv.comp hr.tendsto_atTop)).exists_seq_tendsto_ae
  filter_upwards [slice hb,C.pull (slice ha),ae_all_iff.mpr he] with t ht hu' hh
  have hg := ae_all_iff.mpr hh
  rcases (C.nonneg t).eq_or_lt with hz|hz
  · filter_upwards [ht,hg] with ω hw he'
    refine tendsto_nhds_unique hw (tendsto_const_nhds.congr ?_)
    intro i
    simp only [Function.comp_apply,he',← hz,Real.sqrt_zero,zero_mul]
  filter_upwards [ht,hg,hu' hz] with ω hw he' hv'
  refine tendsto_nhds_unique hw
    (((hv'.comp hp.tendsto_atTop).const_mul _).congr ?_)
  intro i
  exact (he' _).symm

omit [IsProbabilityMeasure μ] in
theorem rate (h : Pull C k g) :
    ∀ᵐ t ∂timeMeasure, Leaf.rate g t = C.d t * Leaf.rate k (C.time t) := by
  filter_upwards [h] with t ht
  rw [Leaf.rate,Leaf.rate,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ht] with ω hω
  rw [hω,mul_pow,Real.sq_sqrt (C.nonneg _)]
end Pull

end RegularCapacity.Physical
end
