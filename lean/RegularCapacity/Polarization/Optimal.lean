import RegularCapacity.Polarization.Predictor

/-!
# Monotonicity and unit slope before the end of an initially slack interval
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

theorem no_improvement {W : Lp ℝ 2 μ} {f : Tail t × ℝ → ℝ} (ht : t ≤ 1)
    (hd : Optimum (natural H) (endpoint H) P D)
    (hs : SlackOn (natural H) (endpoint H) P D (Icc 0 (t:ℝ)))
    (he : AEStronglyMeasurable[sees (exterior H 0 t)] D μ)
    (hf : Realizes (view H t) f D) (hw : Realizes (view H t) (improve (sample H t) f) W) :
    D = W := by
  have hn := preserves_terminal (product H t) hf hw
    (measurable_pi_apply (⟨1,ht⟩ : Ici t)) (endpoint_view H ht) hd.terminal
  apply rigidity H (revealed H) (endpoint_ae H) hd hs hn (smaller (product H t) hf hw)
  intro u hu hh
  have ht' : t ≤ u.toNNReal := NNReal.coe_le_coe.1 (by
    rw [Real.coe_toNNReal _ hu.1]
    exact le_of_not_ge fun h => hh ⟨hu.1,h⟩)
  have hv := later H ht' he hf hw
  rwa [Real.coe_toNNReal _ hu.1] at hv

theorem order_before (ht : t ≤ 1) (hd : Optimum (natural H) (endpoint H) P D)
    (hs : ∀ u ∈ Icc 0 (t:ℝ), row H D u < capacityAt P.h u) :
    ∃ g : ℝ → ℝ, Measurable g ∧
      ⇑((filtration H).predict t D) =ᵐ[μ] (fun ω => g (obs H t ω)) ∧
      ∀ᵐ u ∂(sample H t).prod (sample H t), slope u.1 u.2 (g u.1) (g u.2) := by
  have hu : SlackOn (natural H) (endpoint H) P D (Icc 0 (t:ℝ)) :=
    Bridge.uniform (Bridge.continuous H hd) (capacity_continuous P) le_rfl t.coe_nonneg
      (NNReal.coe_le_coe.2 ht) hs
  have he := removal H (show 0 ≤ t by positivity) ht hd (by
    rw [NNReal.coe_zero]
    obtain ⟨ε,hε,h⟩ := hu
    exact ⟨ε,hε,fun s h' => h s (Ioo_subset_Icc_self h')⟩)
  obtain ⟨f,hf⟩ := coordinates H he
  obtain ⟨W,hw⟩ := exists_improved (product H t) hf
  have hW := no_improvement H ht hd hu he hf hw
  subst W
  exact ⟨expected (law H t) f,expected_meas _ hf.meas,expectation H hf,ordered (product H t) hf hw⟩

theorem independent_pairs (ht : t ≤ 1) (hd : Optimum (natural H) (endpoint H) P D)
    (hs : ∀ u ∈ Icc 0 (t:ℝ), row H D u < capacityAt P.h u) :
    ∀ᵐ w ∂μ.prod μ, slope (obs H t w.1) (obs H t w.2)
      ((filtration H).predict t D w.1) ((filtration H).predict t D w.2) := by
  obtain ⟨g,_,he,hg⟩ := order_before H ht hd hs
  have hp : MeasurePreserving (obs H t) μ (sample H t) := ⟨obs_meas H t,rfl⟩
  filter_upwards [(hp.prod hp).quasiMeasurePreserving.ae hg,
    (measurePreserving_fst (μ := μ) (ν := μ)).quasiMeasurePreserving.ae he,
    (measurePreserving_snd (μ := μ) (ν := μ)).quasiMeasurePreserving.ae he] with w h h₁ h₂
  rw [h₁,h₂]
  exact h

end RegularCapacity.Polarization
end
