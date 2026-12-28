import RegularCapacity.Physical.Fiber

/-!
# Row controls in physical time, including clocks that start at zero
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
  {a : ℝ} {f : Space μ F 1}
open Noise (head)
variable {V : NNReal → Ω → ℝ} {H : IsPreBrownianReal V μ} {B : IsFilteredPreBrownian W F μ}
  {C : Warp.Clock} {D : Lp ℝ 2 μ} {x y : ℝ} {u v : NNReal}
open Stochastic (Integrand ito)
open RegularCapacity.Positive (natural)
open scoped Classical
open Projection (Information)
open ScalarClock (q velocity Schedule forecast)
variable {g : Space μ F 1} {k : Integrand H} {p : ℝ → ℝ}
open Projection (Admissible deficit Within capacityAt)
open ScalarTest (drift)
open ScalarClock (velocity_nonneg)
variable {b : ℝ → Lp ℝ 2 μ} {w : ℝ → ℝ} {ε : ℝ}

/-- The stochastic integrand g is the physical volatility deviation
√q' (σ − 1). The drift control b is recorded as a time-indexed L² class. -/
structure Row (p : ℝ → ℝ) (b : ℝ → Lp ℝ 2 μ) (g : Space μ F 1) : Prop where
  clock : Schedule p
  measurable : AEStronglyMeasurable b timeMeasure
  past : ∀ᵐ t ∂timeMeasure, AEStronglyMeasurable[F t.toNNReal] (b t) μ
  integrable : Integrable (drift p b) timeMeasure
  stopped : ∀ᵐ t ∂timeMeasure, velocity (q p) t = 0 → ∀ᵐ ω ∂μ, g (t.toNNReal,ω) = 0
  nonneg : ∀ᵐ t ∂timeMeasure, ∀ᵐ ω ∂μ, 0 ≤ √(velocity (q p) t) + g (t.toNNReal,ω)

def cost (p : ℝ → ℝ) (b : ℝ → Lp ℝ 2 μ) (g : Space μ F 1) (t : ℝ) : ℝ :=
  ‖b t‖^2 + Leaf.rate g t / p t

def deviation (g : Space μ F 1) (t : ℝ) := -sliceAt g t

def shift (B : IsFilteredPreBrownian W F μ) (p : ℝ → ℝ) (b : ℝ → Lp ℝ 2 μ)
    (g : Space μ F 1) : Lp ℝ 2 μ := (∫ t, drift p b t ∂timeMeasure) + J B g

def root (h : Schedule p) : Noise.Space := (Warp.Clock.schedule h).root_mem.toLp _

theorem root_ae (h : Schedule p) :
    ⇑(root h) =ᵐ[timeMeasure] fun t => √(velocity (q p) t) := MemLp.coeFn_toLp _

def terminal (B : IsFilteredPreBrownian W F μ) (h : Schedule p) (b : ℝ → Lp ℝ 2 μ)
    (g : Space μ F 1) : Lp ℝ 2 μ :=
  (∫ t, drift p b t ∂timeMeasure) + J B (deterministic μ F (root h) + g)

def volatility (p : ℝ → ℝ) (g : Space μ F 1) (z : NNReal × Ω) :=
  let r := √(velocity (q p) z.1)
  max 0 (1 + g z / r)

omit [IsProbabilityMeasure μ] in
theorem volatility_meas (p : ℝ → ℝ) (g : Space μ F 1) :
    Measurable[F.predictable] (volatility p g) := by
  let : MeasurableSpace (NNReal × Ω) := F.predictable
  exact measurable_const.max (measurable_const.add ((Lp.stronglyMeasurable g).measurable.div
    (((ScalarClock.measurable_velocity _).comp (time_measurable F)).sqrt)))

namespace Row
variable (h : Row p b g)
include h

omit [IsProbabilityMeasure μ] in
theorem coefficient :
    ∀ᵐ t ∂timeMeasure, ∀ᵐ ω ∂μ,
      √(velocity (q p) t) * (volatility p g (t.toNNReal,ω) - 1) = g (t.toNNReal,ω) := by
  filter_upwards [ScalarClock.domain,h.stopped,h.nonneg] with t ht hz hu
  rcases (velocity_nonneg (q p) t).eq_or_lt with hp|hp
  · filter_upwards [hz hp.symm] with ω hw
    rw [← hp,Real.sqrt_zero,zero_mul,hw]
  have hv := Real.sqrt_pos.mpr hp
  filter_upwards [hu] with ω hw
  have he : 0 ≤ 1 + g (t.toNNReal,ω) / √(velocity (q p) t) := by
    rw [← neg_le_iff_add_nonneg',le_div_iff₀ hv]
    linarith only [hw]
  simp only [volatility,Real.coe_toNNReal _ ht.1,max_eq_right he,add_sub_cancel_left]
  exact mul_div_cancel₀ _ hv.ne'

omit [IsProbabilityMeasure μ] in
theorem charge : ∀ᵐ t ∂timeMeasure,
    cost p b g t = ‖b t‖ ^ 2 + velocity (q p) t / p t *
      (∫ ω, (volatility p g (t.toNNReal,ω) - 1) ^ 2 ∂μ) := by
  filter_upwards [h.coefficient] with t ht
  rw [cost,Leaf.rate,div_mul_eq_mul_div,← integral_const_mul]
  congr 2
  refine integral_congr_ae ?_
  filter_upwards [ht] with ω hw
  rw [← hw,mul_pow,Real.sq_sqrt (velocity_nonneg _ _)]
end Row

end RegularCapacity.Physical
end

/-!
# Drift and volatility costs on stopped or singular intervals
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
  {a : ℝ} {f : Space μ F 1}
open Noise (head)
variable {V : NNReal → Ω → ℝ} {H : IsPreBrownianReal V μ} {B : IsFilteredPreBrownian W F μ}
  {C : Warp.Clock} {D : Lp ℝ 2 μ} {x y : ℝ} {u v : NNReal}
open Stochastic (Integrand ito)
open RegularCapacity.Positive (natural)
open scoped Classical
open Projection (Information)
open ScalarClock (q velocity Schedule forecast)
variable {g : Space μ F 1} {k : Integrand H} {p : ℝ → ℝ}
open Projection (Admissible deficit Within capacityAt)
open ScalarTest (drift)
open ScalarClock (velocity_nonneg)
variable {b : ℝ → Lp ℝ 2 μ} {w : ℝ → ℝ} {ε : ℝ}

namespace Row
variable (h : Row p b g)
include h

theorem price :
    Projection.price h.clock.clock (drift p b) (deviation g) ≤ᵐ[timeMeasure] cost p b g := by
  filter_upwards [ScalarClock.domain,energy g] with t ht he
  change ‖√(velocity p t) • b t‖^2 / velocity p t +
    ‖-sliceAt g t‖^2 / h.clock.clock.p t ≤ ‖b t‖^2 + Leaf.rate g t / p t
  rw [norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    mul_pow,Real.sq_sqrt (velocity_nonneg _ _),he,h.clock.p_eq,ScalarClock.clamp_eq ht]
  apply add_le_add_left
  rcases (velocity_nonneg p t).eq_or_lt with hz|hz
  · simp [← hz]
  exact le_of_eq (by field_simp)

theorem measurable_price :
    AEStronglyMeasurable (Projection.price h.clock.clock (drift p b) (deviation g)) timeMeasure := by
  have hv : (fun t => ‖deviation g t‖^2) =ᵐ[timeMeasure] Leaf.rate g := by
    simp only [deviation,norm_neg]
    exact energy g
  exact (((h.integrable.aestronglyMeasurable.norm.aemeasurable.pow_const 2).div
    (ScalarClock.measurable_velocity p).aemeasurable).add
      (((Leaf.rate_int g).aemeasurable.congr hv.symm).div
        h.clock.clock.measurable_p.aemeasurable)).aestronglyMeasurable

theorem data (ha : 0 < a) (hi : Integrable w timeMeasure)
    (hc : ∀ᵐ t ∂timeMeasure, a * cost p b g t ≤ w t) :
    Admissible h.clock.clock (drift p b) (deviation g) ∧
    (∀ᵐ t ∂timeMeasure, a *
      Projection.price h.clock.clock (drift p b) (deviation g) t ≤ w t) := by
  have hu := h.price.mono (fun _ ht => mul_le_mul_of_nonneg_left ht ha.le)
  have hm := (hu.and hc).mono fun _ ht => ht.1.trans ht.2
  refine ⟨⟨Eventually.of_forall ?_,?_,?_⟩,hm⟩
  · intro t ht
    change velocity p t = 0 at ht
    simp [drift,ht]
  · filter_upwards [h.clock.stops,h.stopped,sliceAt_ae g] with t ht he hf
    intro hz
    rw [deviation,neg_eq_zero]
    exact Lp.ext (hf.trans (EventuallyEq.trans (he (ht hz)) (Lp.coeFn_zero ℝ 2 μ).symm))
  refine (hi.div_const a).mono' h.measurable_price ?_
  filter_upwards [hm] with t ht
  have hn : 0 ≤ Projection.price h.clock.clock (drift p b) (deviation g) t :=
    add_nonneg (div_nonneg (sq_nonneg _) (h.clock.clock.physical _))
      (div_nonneg (sq_nonneg _) (h.clock.clock.nonneg _))
  rw [Real.norm_eq_abs,abs_of_nonneg hn,le_div_iff₀ ha,mul_comm]
  exact ht

end Row

theorem Aligned.reference (hp : Schedule p) (h : Aligned B H (Warp.Clock.schedule hp)) :
    J B (deterministic μ F (root hp)) = RegularCapacity.Positive.endpoint H := by
  let C := Warp.Clock.schedule hp
  have he : root hp = C.embed (head 1) := by
    have he := C.embed_head 1
    rw [C.finish] at he
    apply Lp.ext
    filter_upwards [he,root_ae hp,ScalarClock.domain] with t ht hv hu
    rw [ht,hv,indicator_of_mem (show t ∈ Iic (1:ℝ) from hu.2)]
    rfl
  rw [integrate,he,← h,Noise.last]

theorem Aligned.endpoint (hp : Schedule p) (h : Aligned B H (Warp.Clock.schedule hp))
    (b : ℝ → Lp ℝ 2 μ) (g : Space μ F 1) :
    terminal B hp b g = RegularCapacity.Positive.endpoint H + shift B p b g := by
  rw [terminal,map_add,h.reference hp,shift,add_left_comm]

end RegularCapacity.Physical
end
