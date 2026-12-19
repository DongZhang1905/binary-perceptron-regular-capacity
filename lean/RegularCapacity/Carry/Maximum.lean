import RegularCapacity.Carry.Budgets

/-!
# The scalar budget problem and the terminal correction problem have identical positive loads
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Carry

open MeasureTheory Filter Topology Set
open ProbabilityTheory Projection RegularCapacity.Positive Brownian
open scoped InnerProductSpace
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {B : NNReal → Ω → ℝ} (H : IsPreBrownianReal B μ)
variable {D W : Lp ℝ 2 μ} {P : Columns.Path} {s t : NNReal}
open Bridge
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM MathFin.FilteredIto.CommonPredictable
open Stochastic
open MathFin.ItoIntegralProcessGeneral
variable {f : Integrand H}
variable {x a : ℝ}

open Remaining

theorem time_law :
    Measure.map ((↑) : NNReal → ℝ) (timeMeasureT 1) =
      volume.restrict (Ioc (0:ℝ) 1) := by
  have he := measurableEmbedding_nnrealCoe
  have hs : Ioc (0:ℝ) 1 ⊆ range ((↑) : NNReal → ℝ) :=
    fun r hr => ⟨⟨r,hr.1.le⟩,rfl⟩
  have hp : (Ioc (0:NNReal) 1) = ((↑) : NNReal → ℝ) ⁻¹' Ioc (0:ℝ) 1 := by ext r; simp
  rw [timeMeasureT,hp,← Measure.restrict_map he.measurable measurableSet_Ioc,timeMeasure,
    he.map_comap,Measure.restrict_restrict_of_subset hs]

theorem integrable (a : ℝ) (f : Integrand H) :
    IntervalIntegrable (rate H a f) volume 0 1 := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
  have hi := (memLp_two_iff_integrable_sq
    (memLp_prod_of_lp 1 (past H) f).aestronglyMeasurable).mp (memLp_prod_of_lp 1 (past H) f)
  unfold IntegrableOn
  rw [← time_law,measurableEmbedding_nnrealCoe.integrable_map_iff]
  simpa only [Function.comp_def,rate,density,Real.toNNReal_coe] using hi.integral_prod_left.const_mul a

theorem represent (ha : 0 < a)
    (hw : Within (filtration H) a (capacityAt P.h 0) (capacityAt P.h) D) :
    ∃ f : Integrand H, Represents H D f ∧ D = correction H (∫ x, D x ∂μ) f := by
  have hm := Canonical.terminal ha hw
  have he : (filtration H).predict (↑(1 : NNReal)) D = D := by
    rw [NNReal.coe_one]
    exact Submodule.starProjection_eq_self_iff.mpr hm
  have hs := predict_eq H 1 D
  rw [he] at hs
  obtain ⟨f,hf,_⟩ := MathFin.exists_itoIntegral_representation (motionPath H)
    H.measurable_mk H.continuous_mk 1 D
    (stronglyMeasurable_condExp.aestronglyMeasurable.congr hs.symm)
  exact ⟨f,hf,eq_sum H hf⟩

def loads (H : IsPreBrownianReal B μ) : Set ℝ :=
  {a | 0 < a ∧ ∃ P x f, Feasible H a P x f}

theorem budget_iff (ha : 0 < a) :
    (∃ P x f, Feasible H a P x f) ↔ TestR (natural H) (endpoint H) a := by
  constructor
  · rintro ⟨P,x,f,h⟩
    obtain ⟨hp,ht,hw⟩ := (equivalence H).mp h
    exact ⟨P,hp,accept_iff.mpr ⟨_,ht,hw⟩⟩
  rintro ⟨P,hp,h⟩
  obtain ⟨Y,hy,hw⟩ := accept_iff.mp h
  obtain ⟨f,_,he⟩ := represent H ha hw
  exact ⟨P,_,f,(equivalence H).mpr ⟨hp,he ▸ hy,he ▸ hw⟩⟩

theorem feasible_iff (ha : 0 < a) :
    (∃ P x f, Feasible H a P x f) ↔ a ≤ Canonical.value :=
  (budget_iff H ha).trans (Canonical.natural_iff H ha)

theorem maximum : IsGreatest (loads H) Canonical.value :=
  ⟨⟨Canonical.maximum.1.1,(feasible_iff H Canonical.maximum.1.1).mpr le_rfl⟩,
    fun _ h => (feasible_iff H h.1).mp h.2⟩

end RegularCapacity.Carry
end
