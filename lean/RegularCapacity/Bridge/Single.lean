import RegularCapacity.Bridge.Inversion

/-!
# Prediction from one Brownian observation before and at the switch
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Bridge

open MeasureTheory Filter Topology Set
open ProbabilityTheory Projection RegularCapacity.Positive
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}
variable {B : NNReal → Ω → ℝ}
open Brownian Tightness
variable (H : IsPreBrownianReal B μ) {s t r : NNReal}
variable [IsProbabilityMeasure μ] {P : Columns.Path} {D : Lp ℝ 2 μ}
variable {q : NNReal}

def Single (H : IsPreBrownianReal B μ) (t : NNReal) (U : Lp ℝ 2 μ) :=
  AEStronglyMeasurable[sees (obs H t)] U μ

omit [IsProbabilityMeasure μ] in
theorem single_iff (t : NNReal) (U : Lp ℝ 2 μ) :
    Single H t U ↔ ∃ f : ℝ → ℝ, Measurable f ∧ ⇑U =ᵐ[μ] (fun ω => f (obs H t ω)) := by
  refine ⟨factor,?_⟩
  rintro ⟨f,hf,he⟩
  exact (hf.comp (sees_meas _)).aestronglyMeasurable.congr he.symm

theorem single_before (hd : Optimum (natural H) (endpoint H) P D)
    (ht : t ≤ 1) (hs : ∀ u ∈ Icc 0 (t:ℝ), row H D u < capacityAt P.h u) :
    Single H t ((filtration H).predict t D) := by
  have hl : (t:ℝ) ≤ 1 := NNReal.coe_le_coe.2 ht
  obtain ⟨ε,he,hu⟩ := uniform (continuous H hd) (capacity_continuous P) le_rfl t.coe_nonneg hl hs
  have h : SlackOn (natural H) (endpoint H) P D (Ioo ((0:NNReal):ℝ) (t:ℝ)) := by
    rw [NNReal.coe_zero]
    exact ⟨ε,he,fun s h => hu s (Ioo_subset_Icc_self h)⟩
  obtain ⟨f,hf,hf'⟩ := factor (end_predictor H (show 0 ≤ t by positivity) ht hd h)
  refine (single_iff H _ _).2 ⟨fun x => f (0,x),hf.comp (measurable_const.prodMk measurable_id),?_⟩
  filter_upwards [hf',hist_zero H] with ω hw hw'
  exact hw.trans (congrArg (fun h => f (h,obs H t ω)) hw')

omit [IsProbabilityMeasure μ] in
theorem inversion_approx {U W : Lp ℝ 2 μ} (ht : 0 < t) (hq : 0 < q)
    (hu : Single H t U) (hw : Single H (t^2/q) W) :
    ∃ V : Lp ℝ 2 μ, Single H q V ∧ ‖U-V‖^2 = ‖U-W‖^2 := by
  obtain ⟨f,hf,hf'⟩ := (single_iff H _ _).1 hu
  obtain ⟨g,hg,hg'⟩ := (single_iff H _ _).1 hw
  have hi := inverse_law H ht hq
  have hm : MemLp (fun ω => g ((t:ℝ)/q*obs H q ω)) 2 μ :=
    (hi.comp (hg.comp measurable_snd)).memLp_snd (MemLp.ae_eq hg' (Lp.memLp W))
  let V := hm.toLp _
  have hv : ⇑V =ᵐ[μ] fun ω => g ((t:ℝ)/q*obs H q ω) := hm.coeFn_toLp
  refine ⟨V,(single_iff H _ _).2 ⟨fun x => g ((t:ℝ)/q*x),
    hg.comp (measurable_const.mul measurable_id),hv⟩,?_⟩
  have he := (hi.comp (((hf.comp measurable_fst).sub (hg.comp measurable_snd)).pow_const 2)).integral_eq
  rw [norm_sq,norm_sq]
  refine (integral_congr_ae ?_).trans (he.symm.trans (integral_congr_ae ?_))
  · filter_upwards [Lp.coeFn_sub U V,hf',hv] with ω h₁ h₂ h₃
    simp only [h₁,Pi.sub_apply,h₂,h₃,Function.comp_apply]
  filter_upwards [Lp.coeFn_sub U W,hf',hg'] with ω h₁ h₂ h₃
  simp only [h₁,Pi.sub_apply,h₂,h₃,Function.comp_apply]

end RegularCapacity.Bridge
end
