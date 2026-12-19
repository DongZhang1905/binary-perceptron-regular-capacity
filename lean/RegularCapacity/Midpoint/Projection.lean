import RegularCapacity.Midpoint.Score
import RegularCapacity.Midpoint.Variance

/-!
# The variance before an exchangeable split is at most the variance after it
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Midpoint

open MeasureTheory Filter Topology Set
open Columns Flow Connector Retiming
open Smoothing (normal)
open scoped Real
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X Y : Ω → ℝ} {M N K : Law} {F H : Signal}
variable {x y z : ℝ} {P : Columns.Path}

theorem exchange_cov {A B : Sample → ℝ} (ha : Bounded (law M) A)
    (hb : Bounded (law M) B) (he : B ∘ exchange =ᵐ[law M] B) :
    Cov (law M) (A ∘ exchange) B = Cov (law M) A B := by
  refine Eq.trans ?_ (Polarization.pull (exchange_law M) (mul_int ha hb).aestronglyMeasurable)
  apply integral_congr_ae
  filter_upwards [he] with p hp
  exact congrArg (A (exchange p) * ·) hp.symm

omit [IsProbabilityMeasure μ] in
theorem swap_cov : Cov μ X Y = Cov μ Y X := by
  unfold Cov
  exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)

theorem compare (hf : Link M N F) (hh : Link N K H)
    (he : last F H ∘ exchange =ᵐ[law M] last F H) : 2*N.moment ≤ M.moment + K.moment := by
  have hx := bounded_law (initial_law M)
  have hy := bounded_law (last_law hf hh)
  have ha := bounded_law (middle_law hf)
  have hp := (middle_law hf).comp (exchange_law M)
  have hb := bounded_law hp
  have hi := bounded_law (Static.initial M)
  have hj := bounded_law hf.output
  have hid : MeasurePreserving (id : ℝ → ℝ) M.μ M.μ := MeasurePreserving.id _
  have hxa : Cov (law M) start (mid F) = M.moment := by
    refine Eq.trans (Polarization.pull (measurePreserving_fst (μ := base M) (ν := normal))
      (mul_int hi hj).aestronglyMeasurable) ?_
    exact (hf.test hid (bounded_law hid).int).trans (self hid)
  have hay : Cov (law M) (mid F) (last F H) = N.moment :=
    (hh.test hf.output hj.int).trans (self hf.output)
  have hxy : Cov (law M) start (last F H) = M.moment :=
    (test hf hh (bounded_law hid).int).trans (self (initial_law M))
  have hab : Cov (law M) (mid F) (mid F ∘ exchange) = M.moment :=
    (hf.test (Static.initial M) hj.int).trans (swap_cov.trans
      ((hf.test hid (bounded_law hid).int).trans (self hid)))
  refine variance hx hy ha hb (self (initial_law M)) (self (last_law hf hh))
    (self (middle_law hf)) (self hp) hay ((exchange_cov ha hy he).trans hay) hxy hxa ?_ hab
  exact swap_cov.trans ((exchange_cov ha hx EventuallyEq.rfl).trans (swap_cov.trans hxa))

end RegularCapacity.Midpoint
end
