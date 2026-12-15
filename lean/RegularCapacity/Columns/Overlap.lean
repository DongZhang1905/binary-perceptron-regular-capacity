import RegularCapacity.Columns.Densities

/-!
# Affinity as a function of the two measures

The continuous test formula shows that the answer is independent
of the reference and allows common test functions at different times.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Columns

open MeasureTheory Filter Topology Set
open Endpoint

variable {μ κ ρ : Measure ℝ} {m k z : ℝ → ℝ}

def overlap (μ κ : Measure ℝ) : ℝ :=
  affinity (μ+κ) (density μ (μ+κ)) (density κ (μ+κ))

def trial (μ κ : Measure ℝ) (z : ℝ → ℝ) : ℝ :=
  (∫ x, z x ∂μ)*(∫ x, (z x)⁻¹ ∂κ)

def values (μ κ : Measure ℝ) := {v : ℝ | ∃ z, ColumnAdmissible z ∧ v = trial μ κ z}

theorem overlap_nonneg (μ κ : Measure ℝ) : 0 ≤ overlap μ κ :=
  integral_nonneg fun _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem trial_eq (hm : Represents μ ρ m) (hk : Represents κ ρ k) (z : ℝ → ℝ) :
    trial μ κ z = columnValue ρ m k z := by
  rw [trial,hm.integral,hk.integral,columnValue]
  simp only [div_eq_mul_inv,mul_comm (k _) _]

theorem dual [IsFiniteMeasure ρ] (hm : Represents μ ρ m) (hk : Represents κ ρ k) :
    IsGLB (values μ κ) ((affinity ρ m k)^2) := by
  simp only [values,trial_eq hm hk]
  exact affinity_glb hm.bounded hk.bounded

variable [IsFiniteMeasure μ] [IsFiniteMeasure κ]

theorem formula (μ κ : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure κ] :
    IsGLB (values μ κ) ((overlap μ κ)^2) :=
  dual (left μ κ) (right μ κ)

theorem independent [IsFiniteMeasure ρ] (hm : Represents μ ρ m) (hk : Represents κ ρ k) :
    overlap μ κ = affinity ρ m k := by
  have he := (formula μ κ).unique (dual hm hk)
  have hp := overlap_nonneg μ κ
  have hf : 0 ≤ affinity ρ m k :=
    integral_nonneg fun _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  nlinarith

theorem trial_bound (μ κ : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure κ]
    (hz : ColumnAdmissible z) : (overlap μ κ)^2 ≤ trial μ κ z :=
  (formula μ κ).1 ⟨z,hz,rfl⟩

theorem one_test : ColumnAdmissible (fun _ => 1) :=
  ⟨continuous_const,1,zero_lt_one,1,fun _ => ⟨le_rfl,le_rfl⟩⟩

omit [IsFiniteMeasure μ] [IsFiniteMeasure κ] in
theorem overlap_sq_le [IsProbabilityMeasure μ] [IsProbabilityMeasure κ] :
    (overlap μ κ)^2 ≤ 1 := by
  simpa [trial] using trial_bound μ κ one_test

omit [IsFiniteMeasure μ] [IsFiniteMeasure κ] in
theorem overlap_le [IsProbabilityMeasure μ] [IsProbabilityMeasure κ] :
    overlap μ κ ≤ 1 := by
  nlinarith [overlap_sq_le (μ := μ) (κ := κ)]
end RegularCapacity.Columns
end
