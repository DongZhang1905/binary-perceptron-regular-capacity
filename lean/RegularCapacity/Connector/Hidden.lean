import RegularCapacity.Connector.Rotation

/-!
# Conditioning the terminal payoff on the partially observed innovation
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Connector

open MeasureTheory Filter Topology Set
open Columns Flow
open Smoothing (normal)
open scoped Real
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X G Y : Ω → ℝ} {M N : Law} {F : Signal} {p : ℝ → ℝ}
variable {s t C : ℝ} {q : ℝ × ℝ → ℝ}

def hidden (F : Signal) (s : ℝ) (z : (ℝ × ℝ) × ℝ) :=
  F.f (z.1.1,√s*z.1.2+√(1-s)*z.2)

theorem marginal_hidden (F : Signal) (hs : s < 1) (z : ℝ × ℝ) :
    (∫ j, hidden F s (z,j) ∂normal) = current F s z := by
  rw [current,position,Heat.normal_eq (F.payoff z.1).meas (sub_pos.mpr hs)]
  rfl

theorem Joint.average (h : Joint μ X G Y M N) (hf : Predicts μ X G Y F)
    (hs : s ∈ Ico (0:ℝ) 1) (hm : Measurable q) (hb : ∀ z, ‖q z‖ ≤ C) :
    (∫ z, q (axis X G s z)*Y z.1 ∂μ.prod normal) =
      ∫ z, q z*current F s z ∂base M := by
  let k := fun z : (ℝ × ℝ) × ℝ => q z.1 * hidden F s z
  have ht : s ∈ Icc (0:ℝ) 1 := ⟨hs.1,hs.2.le⟩
  have hg : Measurable (hidden F s) := by unfold hidden; have := F.measurable; fun_prop
  have hi : Integrable k ((base M).prod normal) :=
    (integ hg (fun z => F.bound _)).bdd_mul (hm.comp measurable_fst).aestronglyMeasurable
      (Eventually.of_forall fun z => hb z.1)
  have he := Polarization.pull (h.axes_law ht) hi.aestronglyMeasurable
  rw [h.replace hf ht hm hb]
  calc
    _ = ∫ z, k (axis X G s z,extra G s z) ∂μ.prod normal := by
      apply integral_congr_ae
      refine Eventually.of_forall fun z => ?_
      simp only [k,hidden,invert X G ht z]
      rfl
    _ = _ := by
      rw [he,integral_prod k hi]
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by
        simp only [k,integral_const_mul,marginal_hidden F hs.2]

end RegularCapacity.Connector
end
