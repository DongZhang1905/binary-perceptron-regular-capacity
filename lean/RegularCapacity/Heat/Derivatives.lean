import RegularCapacity.Heat.Continuity

/-!
# Spatial and time derivatives of the Gaussian convolution
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Heat

open MeasureTheory Filter Topology Set
open ProbabilityTheory
open scoped Real
variable {t x y d L z u : ℝ} {f : ℝ → ℝ}
variable {p p' : ℝ → ℝ → ℝ → ℝ}

theorem differentiate (hp : Regular p) (hp' : Regular p') (hf : Growth f) {u : ℝ}
    {F : ℝ → ℝ × ℝ} (hF : ContinuousAt F u) (ht : 0 < (F u).1)
    (hd : ∀ s, 0 < (F s).1 → ∀ y, HasDerivAt (fun v => p (F v).1 (F v).2 y)
      (p' (F s).1 (F s).2 y) s) :
    HasDerivAt (fun v => conv p f (F v).1 (F v).2) (conv p' f (F u).1 (F u).2) u := by
  obtain ⟨C,_,hC⟩ := hf.bound
  obtain ⟨d,L,hd',hL,h⟩ := neighborhood ht (F u).2
  let S := {s | d ≤ (F s).1 ∧ (F s).1 ≤ L ∧ |(F s).2| ≤ L}
  have hs : S ∈ 𝓝 u := hF.preimage_mem_nhds h
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun v y => p (F v).1 (F v).2 y*f y)
    (F' := fun v y => p' (F v).1 (F v).2 y*f y) hs
    (Eventually.of_forall fun _ => ((hp.measurable _ _).mul hf.measurable).aestronglyMeasurable)
    (integrable hp hf ht _)
    ((hp'.measurable _ _).mul hf.measurable).aestronglyMeasurable
    (Eventually.of_forall fun y s h' => times hp'.dominates hC hd' h'.1 h'.2.1 h'.2.2 y)
    (bound_integrable hL C) (Eventually.of_forall fun y s h' =>
      (hd s (hd'.trans_le h'.1) y).mul_const (f y))).2

theorem first (hf : Growth f) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (conv k f t) (conv kx f t x) x :=
  differentiate heat0 heat1 hf (F := fun y => (t,y)) (continuousAt_const.prodMk_nhds continuousAt_id)
    ht fun y hy z => spatial hy y z

theorem second (hf : Growth f) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (conv kx f t) (conv kxx f t x) x :=
  differentiate heat1 heat2 hf (F := fun y => (t,y)) (continuousAt_const.prodMk_nhds continuousAt_id)
    ht fun y hy z => spatial₂ hy y z

theorem equation (hf : Growth f) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun v => conv k f v x) (conv kxx f t x/2) t := by
  have he : conv kt f t x = conv kxx f t x/2 := by
    simp only [conv,kt,div_mul_eq_mul_div,integral_div]
  rw [← he]
  exact differentiate heat0 heatT hf (F := fun v => (v,x)) (continuousAt_id.prodMk_nhds continuousAt_const)
    ht fun u hu y => temporal hu x y

end RegularCapacity.Heat
end
