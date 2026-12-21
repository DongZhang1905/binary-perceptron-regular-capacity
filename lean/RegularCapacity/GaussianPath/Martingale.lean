import RegularCapacity.GaussianPath.Condition
import Mathlib.Probability.Martingale.Basic

/-!
# The matrix-driven output is a continuous bounded martingale
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open ProbabilityTheory Obstruction Matrix Spectral
open scoped Real
universe u
variable (e : Experiment.{u}) {s t : ℝ}

def filtration : Filtration (Icc (0:ℝ) 1) (inferInstance : MeasurableSpace (Sample e)) :=
  ⟨fun t => info e t.val,fun _ _ h => info_mono e h,fun t => info_le e t.val⟩

theorem tower (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (hst : s ≤ t)
    (j : Fin e.cols) :
    (law e)[fun w => output e t w j | info e s] =ᵐ[law e] fun w => output e s w j :=
  (condExp_congr_ae (conditional e ht j).symm).trans
    ((condExp_condExp_of_le (info_mono e hst) (info_le e t)).trans (conditional e hs j))

theorem martingale (j : Fin e.cols) :
    Martingale (fun t : Icc (0:ℝ) 1 => fun w => output e t.val w j) (filtration e) (law e) :=
  ⟨fun t => (adapted e t.val j).stronglyMeasurable,
    fun s t h => tower e s.property t.property h j⟩

theorem path (j : Fin e.cols) :
    Martingale (fun t : Icc (0:ℝ) 1 => fun w => output e t.val w j) (filtration e) (law e) ∧
      (∀ w, Continuous fun t => output e t w j) ∧
      (∀ t w, ‖output e t w j‖ ≤ 1) ∧
      (∀ w, output e 1 w j = clip (e.F (Y e 1 w)) j) :=
  ⟨martingale e j,fun w => continuous e w j,fun t w => bounded e t w j,
    fun w => congrFun (terminal e w) j⟩

end RegularCapacity.GaussianPath
end
