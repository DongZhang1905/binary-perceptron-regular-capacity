import RegularCapacity.Endpoint.TestContinuity

/-!
# A common exceptional set and the pointwise budget

Each triple of tests may initially have its own null set. Take
countable dense subsets at fixed bounds, then use continuity in the
tests at each good time. Arbitrary compact supports and arbitrary
positive lower bounds for the column test are allowed.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Endpoint

open Spectral

open MeasureTheory Topology TopologicalSpace

variable {S : Type*} [MeasurableSpace S] {ν : Measure S}

theorem simultaneous_nonpos {X : Type*} [TopologicalSpace X] [SeparableSpace X]
    {f : S → X → ℝ} (hc : ∀ s, Continuous (f s))
    (h : ∀ x, ∀ᵐ s ∂ν, f s x ≤ 0) :
    ∀ᵐ s ∂ν, ∀ x, f s x ≤ 0 := by
  obtain ⟨D,hD,hd⟩ := exists_countable_dense X
  have h₀ : ∀ᵐ s ∂ν, ∀ x ∈ D, f s x ≤ 0 :=
    (ae_ball_iff hD).mpr fun x _ => h x
  filter_upwards [h₀] with s hs
  have h₁ : D ⊆ {x | f s x ≤ 0} := fun x hx => hs x hx
  exact fun x => closure_minimal h₁ (isClosed_le (hc s) continuous_const) (hd x)

theorem common_tests {R : S → Rates}
    (h : ∀ l d z, Continuous l → HasCompactSupport l → RowAdmissible d →
      ColumnAdmissible z → ∀ᵐ s ∂ν, (R s).deviation l d z ≤ 0) :
    ∀ᵐ s ∂ν, (R s).Tests := by
  have h₀ : ∀ᵐ s ∂ν, ∀ j, ∀ q : TestsAt j, (R s).evalTest j q ≤ 0 := by
    apply ae_all_iff.mpr
    intro j
    apply simultaneous_nonpos (f := fun s => (R s).evalTest j)
      (fun s => (R s).continuous_evalTest j)
    intro q
    exact h _ _ _ (testL_info q).1 (testL_info q).2.1 (testD_info q).1 (testZ_info q).1
  filter_upwards [h₀] with s hs
  intro l d z hl hk hd hz
  obtain ⟨j,hj⟩ := covers_tests hl hk hd hz
  exact hs j ⟨_,hj⟩

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {R : ℝ → Rates}

theorem ae_budget
    (h : ∀ l d z, Continuous l → HasCompactSupport l → RowAdmissible d →
      ColumnAdmissible z → Integrable (fun t => (R t).deviation l d z) μ ∧
        ∀ ψ, TimeTest ψ → (∫ t, ψ t*(R t).deviation l d z ∂μ) ≤ 0) :
    ∀ᵐ t ∂μ, (R t).a*(R t).cost ≤ (R t).budget := by
  have ht : ∀ᵐ t ∂μ, (R t).Tests := by
    apply common_tests
    intro l d z hl hk hd hz
    exact (h l d z hl hk hd hz).elim localize
  filter_upwards [ht] with t hh
  exact (R t).optimize hh

end RegularCapacity.Endpoint
end
