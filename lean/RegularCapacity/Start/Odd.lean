import RegularCapacity.Start.Monotone

/-!
# Monotone representatives of a symmetric law are odd
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Start

open MeasureTheory Filter Topology Set
open Columns Flow Connector Retiming
open Smoothing (normal)
open scoped Real
variable {M N K : Law} {P : Columns.Path} {F H : Signal}
variable {x y z r t a b : ℝ} {f g : ℝ → ℝ}

theorem compare (hf : Continuous f) (hg : Continuous g) (hm : Monotone f) (hn : Monotone g)
    (hu : MeasurePreserving f normal M.μ) (hv : MeasurePreserving g normal M.μ) :
    f ≤ g := by
  intro x
  by_contra! h
  obtain ⟨c,hc,hd⟩ := exists_between h
  have hs : f ⁻¹' Iio c ⊆ g ⁻¹' Iio c := by
    intro y hy
    have hxy : y < x := lt_of_not_ge fun hh => (hd.trans_le (hm hh)).not_ge (le_of_lt hy)
    exact (hn hxy.le).trans_lt hc
  have hz := measure_sdiff hs (hf.measurable measurableSet_Iio).nullMeasurableSet
    (measure_ne_top normal _)
  rw [hu.measure_preimage measurableSet_Iio.nullMeasurableSet,
    hv.measure_preimage measurableSet_Iio.nullMeasurableSet,tsub_self] at hz
  have := normal_positive
  have hopen : IsOpen ({y | c < f y} ∩ {y | g y < c}) :=
    (isOpen_lt continuous_const hf).inter (isOpen_lt hg continuous_const)
  have hp : 0 < normal ({y | c < f y} ∩ {y | g y < c}) :=
    hopen.measure_pos _ ⟨x,hd,hc⟩
  exact (hp.trans_le (measure_mono (show {y | c < f y} ∩ {y | g y < c} ⊆
    (g ⁻¹' Iio c) \ (f ⁻¹' Iio c) from fun y hy => ⟨hy.2,fun he => (show c < f y from hy.1).not_ge (le_of_lt he)⟩))).ne' hz

theorem symmetric (M : Law) : MeasurePreserving (fun x : ℝ => -x) M.symm.μ M.symm.μ := by
  refine ⟨measurable_id.neg,ext_of_forall_integral_eq_of_IsFiniteMeasure ?_⟩
  intro p
  rw [integral_map (show Measurable (fun x : ℝ => -x) from measurable_id.neg).aemeasurable p.continuous.measurable.aestronglyMeasurable]
  change M.symm.eval (fun x => p (-x)) = M.symm.eval p
  rw [M.average (show Continuous (fun x : ℝ => p (-x)) by fun_prop),M.average p.continuous]
  simp [add_comm]

theorem odd (hf : Continuous f) (hm : Monotone f) (hu : MeasurePreserving f normal M.symm.μ) :
    Function.Odd f := by
  let g := fun x => -f (-x)
  have hg : Continuous g := (hf.comp continuous_id.neg).neg
  have hn : Monotone g := fun _ _ h => neg_le_neg (hm (neg_le_neg h))
  have hp : MeasurePreserving (fun x : ℝ => -x) normal normal :=
    ⟨measurable_id.neg,by rw [Smoothing.normal,ProbabilityTheory.gaussianReal_map_neg,neg_zero]⟩
  have hv : MeasurePreserving g normal M.symm.μ := (symmetric M).comp (hu.comp hp)
  have he := le_antisymm (compare hf hg hm hn hu hv) (compare hg hf hn hm hv hu)
  intro x
  simpa only [g,neg_neg] using congrFun he (-x)

end RegularCapacity.Start
end
