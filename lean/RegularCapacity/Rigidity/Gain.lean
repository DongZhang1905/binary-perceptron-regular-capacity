import RegularCapacity.Rigidity.Independence

/-!
# The covariance gained by revealing the residual
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Rigidity

open MeasureTheory Filter Topology Set
open Columns Flow Connector
open Smoothing (normal)
open scoped Real
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X G Y W : Ω → ℝ} {M N : Law} {F : Signal}

theorem reveal_integral (h : Joint μ X G Y M N) (hf : Predicts μ X G Y F) :
    (∫ ω, error X G Y F ω * Y ω ∂μ) = 2 * ∫ ω, error X G Y F ω ^ 2 ∂μ := by
  have he := residual h F
  have hs := conditional_signal h F
  have hi := he.int.mul_bdd h.last.measurable.aestronglyMeasurable h.last.bound
  have hj : Integrable (fun ω => error X G Y F ω * F.f (pair X G ω)) μ :=
    he.int.mul_bdd hs.measurable.aestronglyMeasurable hs.bound
  nth_rw 1 [← sub_zero (∫ ω, error X G Y F ω * Y ω ∂μ)]
  rw [← annihilate h hf F.measurable F.bound,← integral_sub hi hj,← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun _ => by unfold error; ring

theorem cov_gain (hw : Bounded μ W) (hy : Bounded μ Y) :
    Cov (bias μ W) Prod.snd (fun z => Y z.1) = (∫ ω, W ω * Y ω ∂μ) * gain := by
  have hi : Integrable (fun z : Ω × ℝ => z.2 * Y z.1) (μ.prod normal) :=
    (Smoothing.first.comp_snd μ).mul_bdd
      (hy.measurable.comp measurable_fst).aestronglyMeasurable
      (Measure.quasiMeasurePreserving_fst.ae hy.bound)
  have hh : (fun z : Ω × ℝ => z.2 * Y z.1) = fun z => Y z.1 * z.2 :=
    funext fun _ => mul_comm _ _
  have he : (fun z : Ω × ℝ => perturb W z * (z.2 * Y z.1)) =
      fun z => (W z.1 * Y z.1) * (cap z.2 * z.2) := by
    ext z; unfold perturb; ring
  rw [Cov, change hw hi,he,hh,integral_prod_mul Y (fun x => x), Smoothing.zero,
    mul_zero,zero_add,integral_prod_mul (fun ω => W ω * Y ω) (fun x => cap x * x)]
  rfl

end RegularCapacity.Rigidity
end
