import RegularCapacity.Start.Sort

/-!
# A continuous covariance optimizer is nondecreasing everywhere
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

theorem normal_positive : normal.IsOpenPosMeasure :=
  (ProbabilityTheory.gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure

theorem ordered (hf : Continuous f) (hm : MeasurePreserving f normal M.μ)
    (hh : Cov two Prod.fst (assign f) ≤ Cov normal id f) : Monotone f := by
  have hp : MeasurePreserving Prod.fst two normal := measurePreserving_fst
  have ha : MeasurePreserving (assign f) two M.μ := (hm.comp hp).comp (sort_law hf)
  obtain ⟨hi,h₁⟩ := total_int (bounded_law (hm.comp hp))
  obtain ⟨hj,h₂⟩ := total_int (bounded_law ha)
  have he : Cov two Prod.fst (f ∘ Prod.fst) = Cov normal id f :=
    Polarization.pull hp (measurable_id.mul hf.measurable).aestronglyMeasurable
  have hx : total (f ∘ Prod.fst) ≤ᵐ[two] total (assign f) := by
    refine Eventually.of_forall fun p => ?_
    rw [improvement]
    exact le_add_of_nonneg_right (le_max_left _ _)
  have h := (integral_eq_iff_of_ae_le hi hj hx).mp
    ((integral_mono_ae hi hj hx).antisymm (by rw [h₁,h₂,he]; linarith))
  have hv : (fun p => max 0 (-opposite f p)) =ᵐ[two] (fun _ => (0:ℝ)) := by
    filter_upwards [h] with p hp'
    rw [improvement] at hp'
    linarith
  have := normal_positive
  have hh' := Measure.eq_of_ae_eq hv
    (show Continuous (fun p => max 0 (-opposite f p)) by unfold opposite; fun_prop) continuous_const
  intro x y hxy
  rcases hxy.eq_or_lt with h'|h'
  · rw [h']
  have hz : 0 ≤ opposite f (x,y) := neg_nonpos.mp
    ((le_max_right (0:ℝ) _).trans_eq (congrFun hh' (x,y)))
  exact le_of_not_gt fun hbad =>
    (mul_neg_of_neg_of_pos (sub_neg.2 h') (sub_pos.2 hbad)).not_ge hz

theorem Graphic.mono (h : Graphic P r f) (hc : Continuous f)
    (hp : Full P) (hr : 0 < r) (hr' : r ≤ 1) (hs : Stationary P 0 r) : Monotone f := by
  have hg : MeasurePreserving Prod.fst two normal := measurePreserving_fst
  have ha : MeasurePreserving (assign f) two (P.state r).μ := (h.law.comp hg).comp (sort_law hc)
  obtain ⟨F,hf,_⟩ := Midpoint.exists_link hp le_rfl hr hr' hs
  have hj := joint hp.2 (centered hp.2 hf) hg ha
  exact ordered hc h.law ((le_abs_self _).trans ((hj.reverse hs hr).trans_eq h.optimum.symm))

end RegularCapacity.Start
end
