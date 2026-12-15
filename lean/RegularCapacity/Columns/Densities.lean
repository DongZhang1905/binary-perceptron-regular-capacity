import RegularCapacity.Endpoint.Affinity
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Densities of a pair of column measures

Use their sum as a common reference. Truncating the density at one
changes it only on a null set and gives a bounded representative.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Columns

open MeasureTheory Filter Topology Set
open Endpoint

variable {μ κ ρ : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure κ]
variable {f : ℝ → ℝ}

def density (μ ρ : Measure ℝ) (x : ℝ) := min 1 ((μ.rnDeriv ρ x).toReal)

structure Represents (μ ρ : Measure ℝ) (f : ℝ → ℝ) : Prop where
  bounded : Density f
  law : μ = ρ.withDensity (fun x => ENNReal.ofReal (f x))

omit [IsFiniteMeasure μ] in
theorem Represents.integral (h : Represents μ ρ f) (g : ℝ → ℝ) :
    (∫ x, g x ∂μ) = ∫ x, g x*f x ∂ρ := by
  rw [h.law,integral_withDensity_eq_integral_toReal_smul h.bounded.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    dsimp only
    rw [ENNReal.toReal_ofReal (h.bounded.bounds _).1,smul_eq_mul,mul_comm]

theorem left (μ κ : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure κ] :
    Represents μ (μ+κ) (density μ (μ+κ)) := by
  refine ⟨⟨measurable_const.min (Measure.measurable_rnDeriv μ _).ennreal_toReal,
    fun _ => ⟨le_min zero_le_one ENNReal.toReal_nonneg,min_le_left _ _⟩⟩,?_⟩
  refine Eq.trans (Measure.withDensity_rnDeriv_eq μ (μ+κ)
    (Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl))).symm ?_
  apply withDensity_congr_ae
  filter_upwards [Measure.rnDeriv_add μ κ (μ+κ),Measure.rnDeriv_self (μ+κ)] with x he hf
  have h : μ.rnDeriv (μ+κ) x ≤ 1 := by
    rw [he,Pi.add_apply] at hf
    exact le_self_add.trans_eq hf
  have hr : (μ.rnDeriv (μ+κ) x).toReal ≤ 1 := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top h
  dsimp only [density]
  rw [min_eq_right hr,ENNReal.ofReal_toReal (lt_of_le_of_lt h ENNReal.one_lt_top).ne]

theorem right (μ κ : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure κ] :
    Represents κ (μ+κ) (density κ (μ+κ)) := by
  rw [add_comm]
  exact left κ μ
end RegularCapacity.Columns
end
