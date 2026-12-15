import RegularCapacity.Polarization.View

/-!
# Causality of the averaged predictor for every later observation time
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

/-- Add the base observation to the entire future increment path.
The history at zero is the constant zero function. -/
def restore {t : NNReal} (z : Tail t × ℝ) := ((0 : Iic (0:NNReal) → ℝ),
  fun i => z.1 i + z.2)

theorem restore_meas (t : NNReal) : Measurable (@restore t) :=
  measurable_const.prodMk (Measurable.of_eval fun i =>
    ((measurable_pi_apply i).comp measurable_fst).add measurable_snd)

def trim {t r : NNReal} (h : t ≤ r) (z : Tail t × ℝ) :=
  (fun i : Ici t => z.1 ⟨min i.val r,le_min i.property h⟩,z.2)

theorem trim_meas (h : t ≤ r) : Measurable (trim h) :=
  (Measurable.of_eval fun i : Ici t => (measurable_pi_apply
    (⟨min i.val r,le_min i.property h⟩ : Ici t)).comp measurable_fst).prodMk measurable_snd

omit [IsProbabilityMeasure μ] in
theorem trim_known (h : t ≤ r) : Measurable[info H r] (trim h ∘ view H t) := by
  refine Measurable.prodMk ?_ (Brownian.known H h)
  exact @Measurable.of_eval Ω (Ici t) _ (info H r) _
    (fun ω i => obs H (min i.val r) ω - obs H t ω)
      fun _ => (Brownian.known H (min_le_right _ r)).sub (Brownian.known H h)

omit [IsProbabilityMeasure μ] in
theorem restore_eq (t : NNReal) :
    exterior H 0 t =ᵐ[μ] restore ∘ view H t := by
  filter_upwards [hist_zero H] with ω hw
  simp only [Function.comp_apply,restore,view,exterior,hw,increments,sub_add_cancel]

omit [IsProbabilityMeasure μ] in
theorem trim_eq (h : t ≤ r) :
    cut H 0 t r =ᵐ[μ] restore ∘ trim h ∘ view H t := by
  filter_upwards [hist_zero H] with ω hw
  simp only [Function.comp_apply,restore,trim,view,cut,hw,increments,sub_add_cancel]

omit [IsProbabilityMeasure μ] in
theorem coordinates (h : AEStronglyMeasurable[sees (exterior H 0 t)] D μ) :
    ∃ f : Tail t × ℝ → ℝ, Realizes (view H t) f D := by
  obtain ⟨g,hg,he⟩ := factor h
  exact ⟨g ∘ restore,hg.comp (restore_meas t),he.trans ((restore_eq H t).fun_comp g)⟩

theorem causal (h : t ≤ r) (hd : AEStronglyMeasurable[sees (exterior H 0 t)] D μ) :
    ∃ g : Tail t × ℝ → ℝ,
      Realizes (view H t) (g ∘ trim h) ((filtration H).predict r D) ∧ Measurable g := by
  have hm := cut_predictor H (show 0 ≤ t by positivity) h D hd
  obtain ⟨k,hk,he⟩ := factor hm
  have hg := hk.comp (restore_meas t)
  exact ⟨k ∘ restore,⟨hg.comp (trim_meas h),((natural H).prediction r D).trans
    (he.trans ((trim_eq H h).fun_comp k))⟩,hg⟩

theorem later {W : Lp ℝ 2 μ} {f : Tail t × ℝ → ℝ}
    (h : t ≤ r) (hd : AEStronglyMeasurable[sees (exterior H 0 t)] D μ)
    (hf : Realizes (view H t) f D) (hw : Realizes (view H t) (improve (sample H t) f) W) :
    ‖(filtration H).residual r W‖ ≤ ‖(filtration H).residual r D‖ := by
  obtain ⟨g,hg,hm⟩ := causal H h hd
  obtain ⟨V,hv⟩ := exists_improved (product H t) hg
  have hm' := (improve_meas (sample H t) hm).comp (trim_known H h)
  have he : ⇑V =ᵐ[μ] improve (sample H t) g ∘ trim h ∘ view H t := hv.eq
  apply (best (filtration H) r W V ?_).trans (closer (product H t) hf hg hw hv)
  exact mem_lpMeas_iff_aestronglyMeasurable.2 (hm'.aestronglyMeasurable.congr he.symm)

end RegularCapacity.Polarization
end
