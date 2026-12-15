import RegularCapacity.Flow.Tilt
import RegularCapacity.Columns.Overlap

/-!
# A weighted mean bound on the original probability space
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Flow

open MeasureTheory Filter Topology Set
open ProbabilityTheory Columns
open scoped Real
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {X w : Ω → ℝ} {p : ℝ → ℝ}

theorem quadratic (a b u v : ℝ) (hv : 0 < v) :
    2*a*b*u ≤ a^2*v + b^2*(v⁻¹*u^2) := by
  field_simp
  nlinarith only [sq_nonneg (a*v-b*u)]

theorem weighted_mean (hw : Integrable w μ) (hx : Integrable X μ)
    (hi : Integrable (fun z => (w z)⁻¹*(X z)^2) μ)
    (hp : ∀ z, 0 < w z) (he : 0 < ∫ z, w z ∂μ) :
    (∫ z, X z ∂μ)^2 ≤ (∫ z, w z ∂μ)*(∫ z, (w z)⁻¹*X z^2 ∂μ) := by
  let a := ∫ z, X z ∂μ
  let b := ∫ z, w z ∂μ
  have h := integral_mono (hx.const_mul (2*a*b)) ((hw.const_mul (a^2)).add (hi.const_mul (b^2)))
    (fun z => quadratic a b (X z) (w z) (hp z))
  simp only [Pi.add_apply,integral_add (hw.const_mul (a^2)) (hi.const_mul (b^2)),integral_const_mul] at h
  apply le_of_mul_le_mul_left _ he
  unfold a b at h
  linarith only [h]

theorem glb_scaled {a v : ℝ} (hv : 0 ≤ v) (M N : Law)
    (h : ∀ z, Endpoint.ColumnAdmissible z → a^2 ≤ v*trial M.μ N.μ z) :
    |a| ≤ √v*overlap M.μ N.μ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (overlap_nonneg _ _))
  rw [mul_pow,Real.sq_sqrt hv,sq_abs]
  rcases hv.eq_or_lt with e|hp
  · simpa only [← e,zero_mul] using h _ one_test
  rw [← div_le_iff₀' hp]
  apply (formula M.μ N.μ).2
  rintro _ ⟨z,hz,rfl⟩
  exact (div_le_iff₀' hp).2 (h z hz)

end RegularCapacity.Flow
end
