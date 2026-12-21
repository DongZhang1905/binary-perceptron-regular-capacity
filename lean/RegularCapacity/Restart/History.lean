import RegularCapacity.Restart.Paths

/-!
# Independence of the normalized future from the entire pre-split history
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Restart

open MeasureTheory Filter Topology Set
open ProbabilityTheory Stochastic Continuation
open Canonical (law Paths)
variable {Ξ : Type*} [n : MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
variable {B : NNReal → Ξ → ℝ} {H : IsPreBrownianReal B ν}
variable (d : Anchor H)

abbrev History (d : Anchor H) := ℝ × (Iic d.q → ℝ)

def history (d : Anchor H) (ω : Ξ) : History d :=
  (d.Y ω,fun t => path H t ω)

omit [IsProbabilityMeasure ν] in
theorem hist_meas : Measurable[past H d.q] (history d) :=
  d.seen.prodMk (@Measurable.of_eval Ξ (Iic d.q) (fun _ => ℝ) (past H d.q) _
    (fun ω t => path H t ω) (fun t => Anchor.known (H := H) t.property))

omit [IsProbabilityMeasure ν] in
theorem generates :
    MeasurableSpace.comap (history d) inferInstance = past H d.q := by
  refine le_antisymm (hist_meas d).comap_le ?_
  have hm : Measurable[MeasurableSpace.comap (history d) inferInstance] (history d) :=
    Measurable.of_comap_le le_rfl
  apply iSup_le
  intro t
  apply iSup_le
  intro ht
  exact ((measurable_pi_apply (⟨t,ht⟩ : Iic d.q)).comp (measurable_snd.comp hm)).comap_le

omit [IsProbabilityMeasure ν] in
theorem independent : IndepFun (history d) (fun ω t => d.W t ω) ν := by
  have hm : past H d.q ≤ MeasurableSpace.comap
      (fun ω (t : Iic d.q) => path H t ω) inferInstance := by
    apply iSup_le
    intro i
    apply iSup_le
    intro hi
    exact ((measurable_pi_apply (⟨i,hi⟩ : Iic d.q)).comp
      (Measurable.of_comap_le (f := fun ω (t : Iic d.q) => path H t ω) le_rfl)).comap_le
  let f := fun ω (u : NNReal) => path H (d.q + u) ω - path H d.q ω
  have hi : IndepFun (history d) f ν := indep_of_indep_of_le_left
    (((motionPath H).indepFun_shift d.q).symm) ((generates d).le.trans hm)
  let g := fun (z : Paths) (u : NNReal) => d.k * z (d.r*u)
  have hg : Measurable g := Measurable.of_eval fun _ =>
    measurable_const.mul (measurable_pi_apply _)
  exact hi.comp measurable_id hg

theorem conditional {p : Sample → ℝ} (hp : Measurable p)
    (hi : Integrable (p ∘ read d.Y d.W) ν) :
    ν[p ∘ read d.Y d.W | past H d.q] =ᵐ[ν] fun ω => Bridge.marginal law p (d.Y ω) := by
  let k := fun z : History d × Paths => p (z.1.1,z.2)
  have hk : Measurable k := hp.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hx := (hist_meas d).mono ((past H).le _) le_rfl
  have hy := law_path d.motion d.meas
  have he := Bridge.product_conditional hx hy.measurable (independent d) hk hi
  rw [generates d,hy.map_eq] at he
  exact he

end RegularCapacity.Restart
end
