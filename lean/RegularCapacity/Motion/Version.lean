import RegularCapacity.Motion.Design
import RegularCapacity.Canonical.Invariance

/-!
# Passing to the product model on one full-measure set of paths
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Motion

open MeasureTheory Filter Topology Set
open ProbabilityTheory Spectral Canonical
open scoped Real
variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : I → NNReal → Ω → ℝ}

structure Independent (μ : Measure Ω) (W : I → NNReal → Ω → ℝ) : Prop where
  brownian : ∀ p, IsBrownianReal (W p) μ
  meas : ∀ p t, Measurable (W p t)
  indep : iIndepFun (fun p z t => W p t z) μ

def samplePath (W : I → NNReal → Ω → ℝ) (z : Ω) (p : I) : Paths := fun t => W p t z

omit [IsProbabilityMeasure μ] in
theorem Independent.law (h : Independent μ W) (p : I) :
    MeasurePreserving (fun z => samplePath W z p) μ Canonical.law :=
  process_map (h.brownian p).toIsPreBrownianReal (h.meas p)

theorem Independent.array_law [Fintype I] (h : Independent μ W) :
    MeasurePreserving (samplePath W) μ (copies I Canonical.law) := by
  refine ⟨Measurable.of_eval fun p => (h.law p).measurable,?_⟩
  have h' := (iIndepFun_iff_map_fun_eq_pi_map (fun p => (h.law p).aemeasurable)).mp h.indep
  rw [show samplePath W = (fun z p => samplePath W z p) from rfl,h']
  simp only [(h.law _).map_eq,copies]

omit [IsProbabilityMeasure μ] in
theorem Independent.same (h : Independent μ W) (p : I) :
    ∀ᵐ z ∂μ, ∀ t, IsPreBrownianReal.mk coord observations t (samplePath W z p) = W p t z := by
  obtain ⟨d,hd⟩ := TopologicalSpace.exists_dense_seq NNReal
  have he (n : ℕ) : ∀ᵐ z ∂μ, IsPreBrownianReal.mk coord observations (d n) (samplePath W z p) =
      W p (d n) z := (h.law p).quasiMeasurePreserving.ae_eq_comp (observations.mk_ae_eq (d n))
  filter_upwards [ae_all_iff.mpr he,(h.brownian p).cont] with z hz hc
  exact congrFun (hd.equalizer (observations.continuous_mk (samplePath W z p)) hc (funext hz))

omit [IsProbabilityMeasure μ] in
theorem Independent.version [Fintype I] (h : Independent μ W) :
    ∃ S : Set Ω, MeasurableSet S ∧ (∀ᵐ z ∂μ, z ∈ S) ∧
      ∀ z ∈ S, ∀ p t, IsPreBrownianReal.mk coord observations t (samplePath W z p) = W p t z := by
  obtain ⟨T,hT,hm,ht⟩ := exists_measurable_superset_of_null (ae_iff.mp (ae_all_iff.mpr h.same))
  exact ⟨Tᶜ,hm.compl,by simpa [ae_iff] using ht,
    fun z hz => of_not_not fun hn => hz (hT hn)⟩

end RegularCapacity.Motion
end
