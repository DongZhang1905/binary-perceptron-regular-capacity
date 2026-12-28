import RegularCapacity.Physical.Pair

/-!
# Returning a normalized row to the original time parameter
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

theorem positive (hp : ScalarRow.Inverse p) (ht : a ∈ Ioc (0:ℝ) 1) :
    0 < p a := by
  have hq := hp.strict (left_mem_Icc.mpr zero_le_one) (Ioc_subset_Icc_self ht) ht.1
  rw [q,q,zero_mul] at hq
  exact pos_of_mul_pos_right hq ht.1.le

theorem moving (hp : ScalarRow.Inverse p) :
    ∀ᵐ t ∂timeMeasure, 0 < (Warp.Clock.schedule hp.toSchedule).d t := by
  filter_upwards [hp.product,ScalarClock.inside] with t ht hu
  change 0 < velocity (q p) t
  rw [ht]
  have hh := positive hp (show t ∈ Ioc (0:ℝ) 1 from ⟨hu.1,hu.2.le⟩)
  have hn := mul_nonneg hu.1.le (velocity_nonneg p t)
  linarith only [hh,hn]

namespace Aligned
variable (hc : ScalarRow.Control H p b k)
  (h : Aligned B H (Warp.Clock.schedule hc.clock.toSchedule))
include hc h

theorem row : Row p b (transport B H k) := by
  let C := Warp.Clock.schedule hc.clock.toSchedule
  refine ⟨hc.clock.toSchedule,hc.measurable,?_,hc.integrable,?_,?_⟩
  · filter_upwards [hc.adapted,ScalarClock.domain] with t ht hu
    have hs : t.toNNReal ≤ 1 := by simpa using Real.toNNReal_le_toNNReal hu.2
    have hx : C.time t.toNNReal = ((q p t).toNNReal:ℝ) := by
      rw [Real.coe_toNNReal _ hu.1,Real.coe_toNNReal _ (ScalarRow.reference_mem hc.clock.toSchedule hu).1]
      exact Warp.Clock.schedule_time _ hu
    have he : b t ∈ (Bridge.filtration H).space (↑(q p t).toNNReal) := by
      rwa [Real.coe_toNNReal _ (ScalarRow.reference_mem hc.clock.toSchedule hu).1]
    exact h.observed hs hx he
  · filter_upwards [moving hc.clock] with t ht
    exact fun hz => (ht.ne' hz).elim
  filter_upwards [h.formula k,C.pull (ScalarRow.slice H hc.nonneg),moving hc.clock]
    with t ht hh hv
  filter_upwards [ht,hh hv] with ω hw he
  change 0 ≤ √(C.d t) + transport B H k (t.toNNReal,ω)
  rw [hw]
  exact (show 0 ≤ √(C.d t) * (1 + k ((C.time t).toNNReal,ω)) from
    mul_nonneg (Real.sqrt_nonneg _) he).trans_eq (by ring)

theorem budget :
    cost p b (transport B H k) =ᵐ[timeMeasure] ScalarRow.charge H p b k := by
  filter_upwards [h.rate k,ScalarClock.domain] with t ht hu
  rw [cost,ht,Warp.Clock.schedule_time hc.clock.toSchedule hu,ScalarRow.charge,
    div_mul_eq_mul_div]
  rfl

theorem final_eq : terminal B hc.clock.toSchedule b (transport B H k) =
    RegularCapacity.Positive.endpoint H + ScalarRow.offset H p b k := by
  rw [h.endpoint,shift,h.integral]
  rfl
end Aligned

end RegularCapacity.Physical
end
