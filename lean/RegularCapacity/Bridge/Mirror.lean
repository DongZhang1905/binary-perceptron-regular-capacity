import RegularCapacity.Bridge.Increments

/-!
# Reflection of a predictor at the midpoint in mean square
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

variable [IsProbabilityMeasure μ] {U W : Lp ℝ 2 μ}

abbrev PairValue (s : NNReal) := (Iic s → ℝ) × ℝ
abbrev TripleValue (s : NNReal) := (Iic s → ℝ) × ℝ × ℝ

def loss (f g : PairValue s → ℝ) (z : TripleValue s) :=
  (f (z.1,z.1 ⟨s,mem_Iic.mpr le_rfl⟩+z.2.1+z.2.2)-g (z.1,z.2.1))^2

theorem measurable_loss {f g : PairValue s → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (loss f g) := by
  have he : Measurable (fun z : TripleValue s => z.1 ⟨s,mem_Iic.mpr le_rfl⟩) :=
    (measurable_pi_apply _).comp measurable_fst
  exact ((hf.comp (measurable_fst.prodMk ((he.add measurable_snd.fst).add
    measurable_snd.snd))).sub (hg.comp (measurable_fst.prodMk measurable_snd.fst))).pow_const 2

omit [IsProbabilityMeasure μ] in
theorem left_loss {f g : PairValue s → ℝ} (r t : NNReal)
    (hw : ⇑W =ᵐ[μ] fun ω => f (ends H s t ω))
    (hu : ⇑U =ᵐ[μ] fun ω => g (incView H s s r ω)) :
    ‖W-U‖^2 = ∫ ω, loss f g (triple H s r t ω) ∂μ := by
  rw [norm_sq]
  apply integral_congr_ae
  filter_upwards [hw,hu,Lp.coeFn_sub W U] with ω h₁ h₂ h₃
  simp only [loss,triple,hist,incView,ends,delta,Pi.sub_apply,h₃,h₁,h₂]
  ring_nf

omit [IsProbabilityMeasure μ] in
theorem right_loss {f g : PairValue s → ℝ} (r t : NNReal)
    (hw : ⇑W =ᵐ[μ] fun ω => f (ends H s t ω))
    (hu : ⇑U =ᵐ[μ] fun ω => g (incView H s r t ω)) :
    ‖W-U‖^2 = ∫ ω, loss f g (hist H s ω,delta H r t ω,delta H s r ω) ∂μ := by
  rw [norm_sq]
  apply integral_congr_ae
  filter_upwards [hw,hu,Lp.coeFn_sub W U] with ω h₁ h₂ h₃
  simp only [loss,hist,incView,ends,delta,Pi.sub_apply,h₃,h₁,h₂]
  ring_nf

theorem reflected (h : s ≤ r) (ht : r ≤ t)
    (he : (r:ℝ)-s = (t:ℝ)-r)
    (hw : AEStronglyMeasurable[sees (ends H s t)] W μ)
    (hu : AEStronglyMeasurable[sees (incView H s s r)] U μ) :
    ∃ V : Lp ℝ 2 μ, AEStronglyMeasurable[sees (incView H s r t)] V μ ∧
      ‖W-U‖^2 = ‖W-V‖^2 := by
  obtain ⟨f,hf,hf'⟩ := factor hw
  obtain ⟨g,hg,hg'⟩ := factor hu
  have hsym := exchange H h ht he
  have hd := hsym.comp (hg.comp (measurable_fst.prodMk measurable_snd.fst))
  have h₂ : MemLp (fun ω => g (incView H s r t ω)) 2 μ :=
    hd.memLp_snd (MemLp.ae_eq hg' (Lp.memLp U))
  let V := h₂.toLp _
  have hv : ⇑V =ᵐ[μ] fun ω => g (incView H s r t ω) := h₂.coeFn_toLp
  refine ⟨V,(hg.comp (sees_meas _)).aestronglyMeasurable.congr hv.symm,?_⟩
  rw [left_loss H r t hf' hg',right_loss H r t hf' hv]
  exact (hsym.comp (measurable_loss hf hg)).integral_eq

end RegularCapacity.Bridge
end
