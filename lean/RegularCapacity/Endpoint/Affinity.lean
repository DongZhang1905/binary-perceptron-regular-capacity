import RegularCapacity.Endpoint.ColumnDual

/-!
# Integral Cauchy–Schwarz and the reverse affinity inequality
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Endpoint

open Spectral

open MeasureTheory Filter Topology

theorem integral_cauchy {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {a b c : S → ℝ} (ha : Integrable a μ) (hb : Integrable b μ) (hc : Integrable c μ)
    (hp : ∀ᵐ s ∂μ, 0 ≤ a s ∧ 0 ≤ c s ∧ (b s)^2 ≤ a s*c s) :
    (∫ s, b s ∂μ)^2 ≤ (∫ s, a s ∂μ)*(∫ s, c s ∂μ) := by
  have h (x : ℝ) : 0 ≤ (∫ s, a s ∂μ)*(x*x)+
      (2*(∫ s, b s ∂μ))*x+(∫ s, c s ∂μ) := by
    rw [← integral_const_mul,← integral_mul_const,← integral_mul_const,
      ← integral_add (ha.mul_const _) ((hb.const_mul _).mul_const _),
      ← integral_add (f := fun s => a s*(x*x)+2*b s*x)
        ((ha.mul_const (x*x)).add ((hb.const_mul 2).mul_const x)) hc]
    apply integral_nonneg_of_ae
    filter_upwards [hp] with s hs
    rcases hs.1.eq_or_lt with h₀|h₀
    · have hz : b s = 0 := by nlinarith [hs.2.2]
      simp [← h₀,hz,hs.2.1]
    · apply nonneg_of_mul_nonneg_right _ h₀
      nlinarith only [sq_nonneg (a s*x+b s),hs.2.2]
  have hh := discrim_le_zero h
  unfold discrim at hh
  linarith

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {m k z : ℝ → ℝ}

theorem affinity_le (μ : Measure ℝ) [IsFiniteMeasure μ] (hm : Density m) (hk : Density k)
    (hz : ColumnAdmissible z) :
    (affinity μ m k)^2 ≤ columnValue μ m k z := by
  obtain ⟨hz,c,hc,C,hb⟩ := hz
  apply integral_cauchy (hm.weighted μ hc.le hz.measurable hb)
    ((hm.root.mul hk.root).integrable μ) (hk.divided μ hc hz.measurable hb)
  apply Eventually.of_forall
  intro s
  have h := hc.trans_le (hb s).1
  refine ⟨mul_nonneg h.le (hm.bounds s).1,div_nonneg (hk.bounds s).1 h.le,?_⟩
  rw [mul_pow,Real.sq_sqrt (hm.bounds s).1,Real.sq_sqrt (hk.bounds s).1]
  exact le_of_eq (by field_simp)

theorem affinity_glb [μ.Regular] (hm : Density m) (hk : Density k) :
    IsGLB {x : ℝ | ∃ z, ColumnAdmissible z ∧ x = columnValue μ m k z}
      ((affinity μ m k)^2) := by
  constructor
  · rintro _ ⟨z,hz,rfl⟩
    exact affinity_le μ hm hk hz
  · intro x hx
    exact column_optimize (μ := μ) (F := id) hm hk continuous_id monotone_id
      (fun z hz => hx ⟨z,hz,rfl⟩)

end RegularCapacity.Endpoint
end
