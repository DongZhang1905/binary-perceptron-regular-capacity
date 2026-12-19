import RegularCapacity.Connector.Predict

/-!
# A bounded odd test positively correlated with a standard normal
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

theorem cap_meas : Measurable cap := by unfold cap; fun_prop

theorem cap_odd (x : ℝ) : cap (-x) = -cap x := by
  unfold cap
  rcases le_total x (-1) with h|h
  · rw [min_eq_right (by linarith : x ≤ 1),max_eq_left h,
      min_eq_left (by linarith : 1 ≤ -x),max_eq_right (by norm_num : (-1:ℝ) ≤ 1)]
    norm_num
  rcases le_total x 1 with k|k
  · rw [min_eq_right k,max_eq_right h,min_eq_right (by linarith : -x ≤ 1),
      max_eq_right (by linarith : -1 ≤ -x)]
  rw [min_eq_left k,max_eq_right (by norm_num : (-1:ℝ) ≤ 1),
    min_eq_right (by linarith : -x ≤ 1),max_eq_left (by linarith : -x ≤ -1)]

theorem zero : (∫ x, cap x ∂normal) = 0 := by
  have hp : MeasurePreserving (fun x : ℝ => -x) normal normal :=
    ⟨measurable_id.neg,by rw [Smoothing.normal,ProbabilityTheory.gaussianReal_map_neg,neg_zero]⟩
  have he := Polarization.pull hp cap_meas.aestronglyMeasurable
  simp only [cap_odd,integral_neg] at he
  linarith

def gain := ∫ x, cap x*x ∂normal

theorem probe_int : Integrable (fun x => cap x*x) normal :=
  Smoothing.first.bdd_mul cap_meas.aestronglyMeasurable (Eventually.of_forall cap_bound)

theorem strictly {x : ℝ} (hx : x ≠ 0) : 0 < cap x * x := by
  rcases lt_or_gt_of_ne hx with h|h
  · exact mul_pos_of_neg_of_neg (max_lt (by norm_num) (lt_of_le_of_lt (min_le_right _ _) h)) h
  exact mul_pos (lt_of_lt_of_le (lt_min zero_lt_one h) (le_max_right _ _)) h

theorem gain_pos : 0 < gain := by
  have hh : ∀ᵐ x ∂normal, 0 ≤ cap x*x := Eventually.of_forall fun x => by
    by_cases hx : x = 0
    · simp [hx]
    exact (strictly hx).le
  refine (integral_nonneg_of_ae hh).lt_of_ne fun he => ?_
  have h := (integral_eq_zero_iff_of_nonneg_ae hh probe_int).mp he.symm
  have hz : (∫ x, x^2 ∂normal) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [h] with x hx
    by_cases hx' : x = 0
    · simp [hx']
    exact ((strictly hx').ne' hx).elim
  linarith [Smoothing.second]

end RegularCapacity.Rigidity
end
