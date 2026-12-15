import RegularCapacity.Columns.Kernel
import RegularCapacity.Columns.Semicontinuity

/-!
# Extraction of a time-rate measure

The joint probability measures are supported on a single compact
rectangle. Their first marginals are all Lebesgue time. Continuity of
the first projection preserves that marginal in the limit.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Columns

open MeasureTheory Filter Topology Set
open Endpoint
open ProbabilityTheory

instance : IsProbabilityMeasure time :=
  ⟨by simp [time,Real.volume_Ioc]⟩

def joint (P : Path) : ProbabilityMeasure (ℝ × ℝ) :=
  ⟨time ⊗ₘ P.kernel,by infer_instance⟩

theorem joint_support (P : Path) :
    ∀ᵐ x ∂(joint P : Measure (ℝ × ℝ)), x ∈ (Icc 0 1) ×ˢ (Icc (-1) 1) := by
  apply Measure.ae_compProd_of_ae_ae (measurableSet_Icc.prod measurableSet_Icc)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact (P.rate s).support.mono fun _ hx => ⟨⟨hs.1.le,hs.2⟩,hx⟩

theorem time_marginal {P : ℕ → Path} {ρ : ProbabilityMeasure (ℝ × ℝ)}
    (ht : Tendsto (fun n => joint (P n)) atTop (𝓝 ρ)) :
    (ρ : Measure (ℝ × ℝ)).fst = time := by
  have hf := (ProbabilityMeasure.continuous_map
    (continuous_fst (X := ℝ) (Y := ℝ))).continuousAt.tendsto.comp ht
  have he : (fun p : ProbabilityMeasure (ℝ × ℝ) => p.map Prod.fst) ρ = (⟨time,inferInstance⟩ : ProbabilityMeasure ℝ) := by
    apply tendsto_nhds_unique hf
    apply tendsto_const_nhds.congr
    intro n
    apply Subtype.ext
    exact (Measure.fst_compProd time (P n).kernel).symm
  exact congrArg (fun p : ProbabilityMeasure ℝ => p.val) he

theorem joint_subsequence (P : ℕ → Path) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∃ κ : Kernel ℝ ℝ, ∃ _ : IsMarkovKernel κ,
      Tendsto (fun n => joint (P (r n))) atTop
        (𝓝 (⟨time ⊗ₘ κ,by infer_instance⟩ : ProbabilityMeasure (ℝ × ℝ))) := by
  obtain ⟨ρ,r,hr,hρ⟩ := tight_extract (isCompact_Icc.prod isCompact_Icc)
    (fun n => joint (P n)) (fun n => joint_support (P n))
  let η : Measure (ℝ × ℝ) := ρ
  have he : η.fst = time := time_marginal (P := P ∘ r) hρ
  refine ⟨r,hr,η.condKernel,inferInstance,?_⟩
  have hh : (⟨time ⊗ₘ η.condKernel,by infer_instance⟩ :
      ProbabilityMeasure (ℝ × ℝ)) = ρ := by
    apply Subtype.ext
    change time ⊗ₘ η.condKernel = η
    rw [← he,Measure.disintegrate]
  rw [hh]
  exact hρ
end RegularCapacity.Columns
end
