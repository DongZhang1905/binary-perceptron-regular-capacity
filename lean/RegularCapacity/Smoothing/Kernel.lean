import RegularCapacity.Smoothing.Energy

/-!
# Gaussian convolution of the displacement before the endpoint
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Smoothing

open MeasureTheory Filter Topology Set
open Polarization Bridge Remaining
open ProbabilityTheory Projection RegularCapacity.Positive
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}
variable {B : NNReal → Ω → ℝ}
open Brownian Tightness
variable (H : IsPreBrownianReal B μ) {s t r : NNReal}
variable [IsProbabilityMeasure μ] {P : Columns.Path} {D : Lp ℝ 2 μ}
variable {q : NNReal}
variable {U f : ℝ → ℝ}

abbrev noise (t q : NNReal) := gaussianReal 0 (q-t)

def heat (t q : NNReal) (f : ℝ → ℝ) (x : ℝ) := ∫ y, f (x+y) ∂noise t q

def two (t q : NNReal) (ω : Ω) := (obs H t ω,delta H t q ω)

omit [IsProbabilityMeasure μ] in
theorem increment_law (ht : t ≤ q) : μ.map (delta H t q) = noise t q := by
  have he : nndist (q:ℝ) (t:ℝ) = q-t := by
    apply NNReal.eq
    rw [coe_nndist,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.2 ht)),NNReal.coe_sub ht]
  unfold delta noise
  exact ((motion H).hasLaw_sub q t).map_eq.trans (congrArg (gaussianReal 0) he)

theorem pair (ht : t ≤ q) :
    MeasurePreserving (two H t q) μ ((gaussianReal 0 t).prod (noise t q)) := by
  have hi : IndepFun (obs H t) (delta H t q) μ :=
    indep_of_indep_of_le_left (Brownian.indep H ht).symm (Brownian.known H le_rfl).comap_le
  refine ⟨(obs_meas H t).prodMk (meas_delta H t q),?_⟩
  unfold two
  rw [hi.map_prod_eq_prod_map_map (obs_meas H _).aemeasurable (meas_delta H _ _).aemeasurable,
    increment_law H ht,((motion H).hasLaw_eval t).map_eq]

theorem heat_meas (t q : NNReal) (hf : Measurable f) : Measurable (heat t q f) :=
  meas_marginal (noise t q) (hf.comp (measurable_fst.add measurable_snd))

theorem conditional (ht : t ≤ q) (hf : Measurable f) (he : ⇑D =ᵐ[μ] f ∘ obs H q) :
    ⇑((filtration H).predict t D) =ᵐ[μ] (fun ω => heat t q f (obs H t ω)) := by
  let g (z : (Iic t → ℝ) × ℝ) := f (z.1 ⟨t,mem_Iic.mpr le_rfl⟩+z.2)
  have hg : Measurable g := hf.comp (((measurable_pi_apply _).comp measurable_fst).add measurable_snd)
  have hi : ⇑D =ᵐ[μ] fun ω => g (hist H t ω,delta H t q ω) := by
    filter_upwards [he] with ω hw
    simp only [hw,Function.comp_apply,g,hist,delta,Pi.sub_apply,add_sub_cancel]
  have hn := ((Lp.memLp D).integrable (by norm_num : (1:ENNReal) ≤ 2)).congr hi
  have h := product_conditional (hist_is_measurable H t) (meas_delta H t q) (right_indep H ht) hg hn
  rw [increment_law H ht] at h
  refine ((natural H).prediction t D).trans ?_
  change μ[D | info H t] =ᵐ[μ] _
  rw [info_eq]
  exact (condExp_congr_ae hi).trans h

theorem before (ht : t ≤ q) (hm : Measurable U) (h : Represents H D q U) :
    ⇑((filtration H).predict t D) =ᵐ[μ] (fun ω => heat t q (shift U) (obs H t ω)) := by
  have hp := conditional H ht (hm.sub measurable_id) (pred H h)
  rwa [tower _ (NNReal.coe_le_coe.2 ht)] at hp

end RegularCapacity.Smoothing
end
