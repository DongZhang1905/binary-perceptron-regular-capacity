import RegularCapacity.Start.Interior

/-!
# Exchanging the two observations precisely on the inversion event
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

abbrev two := normal.prod normal
abbrev swap (p : ℝ × ℝ) := p.swap

def opposite (f : ℝ → ℝ) (p : ℝ × ℝ) := (p.1 - p.2) * (f p.1 - f p.2)

def order (f : ℝ → ℝ) (p : ℝ × ℝ) := if opposite f p < 0 then swap p else p

theorem swap_eq (f : ℝ → ℝ) (p : ℝ × ℝ) : opposite f (swap p) = opposite f p := by
  simp only [opposite,swap,Prod.fst_swap,Prod.snd_swap]; ring

theorem sort_law (hf : Continuous f) : MeasurePreserving (order f) two two := by
  let S := {p | opposite f p < 0}
  have hc : Continuous (opposite f) := by unfold opposite; fun_prop
  have hs : MeasurableSet S := measurableSet_lt hc.measurable measurable_const
  have hm : Measurable (order f) := Measurable.ite hs measurable_swap measurable_id
  refine ⟨hm,?_⟩
  ext E he
  have h₁ : order f ⁻¹' E ∩ S = swap ⁻¹' (E ∩ S) := by
    ext p
    by_cases h : opposite f p < 0 <;> simp [S,order,h,swap_eq]
  have h₂ : order f ⁻¹' E \ S = E \ S := by
    ext p
    by_cases h : opposite f p < 0 <;> simp [S,order,h]
  have hp : MeasurePreserving swap two two := Measure.measurePreserving_swap
  rw [Measure.map_apply hm he,← measure_inter_add_sdiff _ hs,h₁,h₂,
    hp.measure_preimage (he.inter hs).nullMeasurableSet, measure_inter_add_sdiff E hs]

def assign (f : ℝ → ℝ) (p : ℝ × ℝ) := f (order f p).1

def total (Y : ℝ × ℝ → ℝ) (p : ℝ × ℝ) := p.1*Y p + (swap p).1 * Y (swap p)

theorem improvement (f : ℝ → ℝ) (p : ℝ × ℝ) :
    total (assign f) p = total (f ∘ Prod.fst) p + max 0 (-opposite f p) := by
  by_cases h : opposite f p < 0
  · simp only [total,assign,order,swap_eq,h,ite_true,max_eq_right (neg_nonneg.mpr h.le)]
    simp only [Function.comp_apply,opposite,swap,Prod.swap_swap,Prod.fst_swap]
    ring
  simp only [total,assign,order,swap_eq,h,ite_false,max_eq_left (neg_nonpos.mpr (not_lt.mp h)),
    add_zero,Function.comp_apply]

theorem total_int {Y : ℝ × ℝ → ℝ} (hy : Bounded two Y) :
    Integrable (total Y) two ∧ (∫ p, total Y p ∂two) = 2 * Cov two Prod.fst Y := by
  have hs : MeasurePreserving swap two two := Measure.measurePreserving_swap
  have hg : Integrable Prod.fst two := Smoothing.first.comp_fst normal
  have hi := hg.mul_bdd hy.measurable.aestronglyMeasurable hy.bound
  have hj := (hs.integrable_comp hi.aestronglyMeasurable).2 hi
  refine ⟨hi.add hj,?_⟩
  simp only [Function.comp_def] at hj
  unfold total
  rw [integral_add hi hj,Polarization.pull hs hi.aestronglyMeasurable,two_mul]
  rfl

end RegularCapacity.Start
end
