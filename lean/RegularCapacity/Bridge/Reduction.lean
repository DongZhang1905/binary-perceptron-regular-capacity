import RegularCapacity.Bridge.Product

/-!
# Which observations survive projection of an exterior payoff
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Bridge

open MeasureTheory Filter Topology Set
open ProbabilityTheory
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}
variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
variable {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}

variable [IsProbabilityMeasure μ] {T : Ω → ℝ}

/-- If Z is visible at X and Y is independent of X, the projection
of any function of (Z,Y) onto X depends only on Z. No countability
assumption is made on the sets of path coordinates. -/
theorem reduction (hx : Measurable X) (hy : Measurable Y)
    (hi : IndepFun X Y μ) (hz : Measurable[MeasurableSpace.comap X inferInstance] Z)
    (ht : Integrable T μ)
    (hm : AEStronglyMeasurable[MeasurableSpace.comap (fun ω => (Z ω,Y ω)) inferInstance] T μ) :
    AEStronglyMeasurable[MeasurableSpace.comap Z inferInstance]
      (μ[T | MeasurableSpace.comap X inferInstance]) μ := by
  obtain ⟨f,hf,hf'⟩ := factor hm
  let A (ω) := (X ω,Z ω)
  have ha : Measurable A := hx.prodMk (hz.mono hx.comap_le le_rfl)
  have he : MeasurableSpace.comap A inferInstance = MeasurableSpace.comap X inferInstance := by
    exact (MeasurableSpace.comap_prodMk X Z).trans (sup_eq_left.2 hz.comap_le)
  have hi' : IndepFun A Y μ := by
    change Indep (MeasurableSpace.comap A inferInstance) (MeasurableSpace.comap Y inferInstance) μ
    rw [he]
    exact hi
  let g (u : (α × γ) × β) := f (u.1.2,u.2)
  have hg : Measurable g := hf.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have h := product_conditional ha hy hi' hg (ht.congr hf')
  rw [he] at h
  have hz' : Measurable[MeasurableSpace.comap Z inferInstance] Z :=
    Measurable.of_comap_le le_rfl
  exact ((meas_marginal (μ.map Y) hf).comp hz').aestronglyMeasurable.congr
    ((condExp_congr_ae hf').trans h).symm

end RegularCapacity.Bridge
end
