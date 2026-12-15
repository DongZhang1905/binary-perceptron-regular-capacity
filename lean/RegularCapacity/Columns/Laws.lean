import RegularCapacity.Columns.Countable
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Weakly specified column paths

State and rate laws are supported in the closed unit interval about
zero. Time is extended constantly outside the working interval when
needed. Weak measurability suffices for the affinity.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Columns

open MeasureTheory Filter Topology Set
open Endpoint

structure Law where
  μ : Measure ℝ
  probability : IsProbabilityMeasure μ
  support : ∀ᵐ x ∂μ, x ∈ Icc (-1:ℝ) 1

attribute [instance] Law.probability

def Law.eval (M : Law) (f : ℝ → ℝ) := ∫ x, f x ∂M.μ

theorem Law.integrable (M : Law) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f M.μ := by
  have hi : IntegrableOn f (Icc (-1:ℝ) 1) M.μ :=
    hf.continuousOn.integrableOn_compact isCompact_Icc
  rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem M.support] at hi

theorem Law.const (M : Law) (c : ℝ) : M.eval (fun _ => c) = c := by simp [eval]

structure Path where
  state : ℝ → Law
  rate : ℝ → Law
  continuous : ∀ f, Continuous f → Continuous fun s => (state s).eval f
  measurable : ∀ f, Continuous f → Measurable fun s => (rate s).eval f

namespace Path
variable (P : Path)

def h (s : ℝ) := overlap (P.state s).μ (P.rate s).μ

theorem range (s : ℝ) : P.h s ∈ Icc 0 1 := ⟨overlap_nonneg _ _,overlap_le⟩

theorem eval_measurable {z : ℝ → ℝ} (hz : ColumnAdmissible z) :
    Measurable fun s => trial (P.state s).μ (P.rate s).μ z := by
  obtain ⟨hc,c,hc',_,hb⟩ := hz
  exact (P.continuous z hc).measurable.mul
    (P.measurable _ (hc.inv₀ fun x => (hc'.trans_le (hb x).1).ne'))

theorem sq_measurable : Measurable fun s => P.h s^2 := by
  apply measurable_of_Iio
  intro r
  have he : (fun s => P.h s^2) ⁻¹' Iio r =
      ⋃ j, {s | ∃ q : TestsAt j, trial (P.state s).μ (P.rate s).μ (testZ q) < r} := by
    ext s
    simp only [mem_preimage,mem_Iio,h,below,mem_iUnion,mem_ofPred_eq]
  rw [he]
  apply MeasurableSet.iUnion
  intro j
  exact measurable_test_union (f := fun s q =>
      trial (P.state s).μ (P.rate s).μ (testZ q))
    (fun s => continuous_trial _ _ j) (fun q => P.eval_measurable (testZ_info q).1) r

theorem measurable_h : Measurable P.h := by
  simpa only [Real.sqrt_sq (P.range _).1] using P.sq_measurable.sqrt

theorem integrable_sq (u v : ℝ) : IntegrableOn (fun s => P.h s^2) (Ioc u v) := by
  refine (integrable_const (μ := volume.restrict (Ioc u v)) (1:ℝ)).mono'
    P.sq_measurable.aestronglyMeasurable ?_
  apply Eventually.of_forall
  intro s
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact overlap_sq_le

end Path
end RegularCapacity.Columns
end
