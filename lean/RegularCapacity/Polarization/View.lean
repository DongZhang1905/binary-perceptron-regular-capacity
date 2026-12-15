import RegularCapacity.Polarization.Realize

/-!
# The observation and future increments in product coordinates
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Polarization

open MeasureTheory Filter Topology Set
open Bridge Remaining
open ProbabilityTheory Projection RegularCapacity.Positive
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}
variable {B : NNReal → Ω → ℝ}
open Brownian Tightness
variable (H : IsPreBrownianReal B μ) {s t r : NNReal}
variable [IsProbabilityMeasure μ] {P : Columns.Path} {D : Lp ℝ 2 μ}
abbrev Tail (t : NNReal) := Ici t → ℝ

def increments (t : NNReal) (ω : Ω) (i : Ici t) := obs H i ω-obs H t ω

def view (t : NNReal) (ω : Ω) := (increments H t ω,obs H t ω)

abbrev law (t : NNReal) := μ.map (increments H t)
abbrev sample (t : NNReal) := μ.map (obs H t)

omit [IsProbabilityMeasure μ] in
theorem increments_meas (t : NNReal) : Measurable (increments H t) :=
  Measurable.of_eval fun _ => (obs_meas H _).sub (obs_meas H _)

omit [IsProbabilityMeasure μ] in
theorem inc_indep (t : NNReal) : Indep (sees (increments H t)) (info H t) μ := by
  apply indep_of_indep_of_le_left (future_indep H t)
  exact (@Measurable.of_eval Ω (Ici t) _ (sees (future H t)) _ (increments H t)
    fun i => after H i.property).comap_le

instance law_prob (H : IsPreBrownianReal B μ) (t : NNReal) : IsProbabilityMeasure (law H t) :=
  ⟨by rw [law,Measure.map_apply (increments_meas H t) MeasurableSet.univ,preimage_univ,measure_univ]⟩

instance sample_prob (H : IsPreBrownianReal B μ) (t : NNReal) : IsProbabilityMeasure (sample H t) :=
  ⟨by rw [sample,Measure.map_apply (obs_meas H t) MeasurableSet.univ,preimage_univ,measure_univ]⟩

theorem product (t : NNReal) :
    MeasurePreserving (view H t) μ ((law H t).prod (sample H t)) := by
  have h : IndepFun (increments H t) (obs H t) μ :=
    indep_of_indep_of_le_right (inc_indep H t) (Brownian.known H le_rfl).comap_le
  exact ⟨(increments_meas H t).prodMk (obs_meas H t),
    h.map_prod_eq_prod_map_map (increments_meas H t).aemeasurable (obs_meas H t).aemeasurable⟩

theorem expectation {f : Tail t × ℝ → ℝ} (hf : Realizes (view H t) f D) :
    ⇑((filtration H).predict t D) =ᵐ[μ] (fun ω => expected (law H t) f (obs H t ω)) := by
  let g (z : (Iic t → ℝ) × Tail t) := f (z.2,z.1 ⟨t,mem_Iic.mpr le_rfl⟩)
  have hg : Measurable g := hf.meas.comp (measurable_snd.prodMk
    ((measurable_pi_apply _).comp measurable_fst))
  have he : ⇑D =ᵐ[μ] fun ω => g (hist H t ω,increments H t ω) := hf.eq
  have hi : IndepFun (hist H t) (increments H t) μ := by
    have h := (inc_indep H t).symm
    rw [info_eq] at h
    exact h
  have ht := ((Lp.memLp D).integrable (by norm_num : (1:ENNReal) ≤ 2)).congr he
  refine ((natural H).prediction t D).trans ?_
  change μ[D | info H t] =ᵐ[μ] _
  rw [info_eq]
  exact (condExp_congr_ae he).trans (product_conditional
    (hist_is_measurable H t) (increments_meas H t) hi hg ht)

omit [IsProbabilityMeasure μ] in
theorem endpoint_view (ht : t ≤ 1) :
    ⇑(endpoint H) =ᵐ[μ] fun ω => (view H t ω).2 + (view H t ω).1 ⟨1,ht⟩ := by
  filter_upwards [(endpoint_ae H).trans (obs_eq H 1)] with ω hw
  simp only [hw,view,increments,add_sub_cancel]

end RegularCapacity.Polarization
end
