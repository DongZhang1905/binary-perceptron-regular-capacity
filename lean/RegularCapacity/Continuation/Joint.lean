import RegularCapacity.Continuation.Clock
import RegularCapacity.Innovation.Projection

/-!
# The Brownian filtration generated jointly by the initial margin and future increments
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Continuation.Anchor

open MeasureTheory Filter Topology Set
open ProbabilityTheory Stochastic MathFin.ItoIntegralL2 Predictable
open scoped InnerProductSpace Real
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}
variable {B : NNReal → Ω → ℝ} {H : IsPreBrownianReal B μ}
variable {s t a b : NNReal} {D : Lp ℝ 2 μ} {P : Columns.Path}
variable (d : Anchor H) {A : Set Ω}

abbrev seed := MeasurableSpace.comap d.Y inferInstance

def joint : Filtration NNReal m where
  seq u := d.seed ⊔ natFiltration d.meas u
  mono' _ _ h := sup_le_sup_left ((natFiltration d.meas).mono h) _
  le' u := sup_le (d.seen.comap_le.trans ((past H).le _)) ((natFiltration d.meas).le u)

theorem seed_le (u : NNReal) : d.seed ≤ d.joint u := le_sup_left

theorem adapted (u : NNReal) : Measurable[d.joint u] (d.W u) :=
  ((stronglyAdapted_natFiltration d.meas u).measurable).mono le_sup_right le_rfl

theorem Y_meas (u : NNReal) : Measurable[d.joint u] d.Y :=
  Measurable.of_comap_le (d.seed_le u)

theorem smaller (u : NNReal) : d.joint u ≤ past H (d.clock u) := by
  apply sup_le (d.seen.comap_le.trans ((past H).mono (d.after u)))
  apply iSup_le
  intro t
  apply iSup_le
  intro ht
  exact (d.W_seen t).comap_le.trans ((past H).mono (d.increasing.monotone ht))

theorem increment (s t : NNReal) :
    d.W t - d.W s = fun ω => d.k * (path H (d.clock t) ω - path H (d.clock s) ω) := by
  ext ω
  simp only [Pi.sub_apply,W,← mul_sub,sub_sub_sub_cancel_right]

theorem brownian : IsFilteredPreBrownian d.W d.joint μ := by
  refine ⟨d.motion,fun u => (d.adapted u).stronglyMeasurable,?_⟩
  intro u v huv
  have hf : IsFilteredPreBrownian (path H) (past H) μ :=
    (motionPath H).isFilteredPreBrownian H.measurable_mk
  have hi := hf.indep _ _ (d.increasing.monotone huv)
  refine indep_of_indep_of_le_right (indep_of_indep_of_le_left hi ?_) (d.smaller u)
  rw [d.increment]
  let g := path H (d.clock v) - path H (d.clock u)
  have hm : Measurable[MeasurableSpace.comap g inferInstance] g := Measurable.of_comap_le le_rfl
  exact (hm.const_mul d.k).comap_le

theorem joined : d.joint 1 = d.seed ⊔ Innovation.natural d.brownian 1 := rfl

theorem observed (ha : MeasurableSet[d.joint s] A) :
    ∃ E : Set Ω, MeasurableSet[Brownian.info H (d.clock s)] E ∧ A =ᵐ[μ] E :=
  Stochastic.event H (d.smaller s _ ha)

end RegularCapacity.Continuation.Anchor
end
