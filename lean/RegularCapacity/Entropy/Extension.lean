import RegularCapacity.Columns.ReflectedEquation
import RegularCapacity.Projection.Link
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Extending a column test from the box by integrating its curvature
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Entropy

open MeasureTheory Filter Topology Set
open Columns Projection
variable {a r t x : ℝ} {P : Columns.Path}

def primitive (d : ℝ → ℝ) (x : ℝ) := ∫ s in (0:ℝ)..x, d s

theorem primitive_deriv {d : ℝ → ℝ} (h : Continuous d) (x : ℝ) :
    HasDerivAt (primitive d) (d x) x :=
  intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

theorem primitive_cont {d : ℝ → ℝ} (h : Continuous d) : Continuous (primitive d) :=
  continuous_iff_continuousAt.2 fun x => (primitive_deriv h x).continuousAt

def extend (c b : ℝ) (g : ℝ → ℝ) (hg : Continuous g) : Test where
  f x := c+primitive (fun y => b+primitive g y) x
  d x := b+primitive g x
  dd := g
  first x := (primitive_deriv (continuous_const.add (primitive_cont hg)) x).const_add _
  second x := (primitive_deriv hg x).const_add _
  continuous := hg

theorem box_integral {f d : ℝ → ℝ} (hd : Continuous d)
    (hf : ∀ x ∈ Icc (-1:ℝ) 1, HasDerivAt f (d x) x)
    (hx : x ∈ Icc (-1:ℝ) 1) : f 0 + primitive d x = f x := by
  have ht : uIcc (0:ℝ) x ⊆ Icc (-1:ℝ) 1 := uIcc_subset_Icc (by constructor <;> norm_num) hx
  rw [primitive,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu => hf u (ht hu)) (hd.intervalIntegrable _ _)]
  ring

theorem extension {f d g : ℝ → ℝ} (hg : Continuous g)
    (hf : ∀ x ∈ Icc (-1:ℝ) 1, HasDerivAt f (d x) x)
    (hd : ∀ x ∈ Icc (-1:ℝ) 1, HasDerivAt d (g x) x)
    (hx : x ∈ Icc (-1:ℝ) 1) :
    (extend (f 0) (d 0) g hg).f x = f x := by
  refine box_integral (d := fun y => d 0 + primitive g y)
    (continuous_const.add (primitive_cont hg)) (fun y hy => ?_) hx
  rw [box_integral hg hd hy]
  exact hf y hy

theorem eval_extension (M : Law) {f d g : ℝ → ℝ} (hg : Continuous g)
    (hf : ∀ x ∈ Icc (-1:ℝ) 1, HasDerivAt f (d x) x)
    (hd : ∀ x ∈ Icc (-1:ℝ) 1, HasDerivAt d (g x) x) :
    M.eval (extend (f 0) (d 0) g hg).f = M.eval f :=
  integral_congr_ae (M.support.mono fun _ hx => extension hg hf hd hx)

end RegularCapacity.Entropy
end
