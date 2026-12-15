import RegularCapacity.Polarization.Optimal

/-!
# Passing the two-point inequalities to a possibly tight endpoint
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
variable {q : NNReal}

theorem slope_limit {a b c d : ℕ → ℝ} {x y u v : ℝ}
    (ha : Tendsto a atTop (𝓝 x)) (hb : Tendsto b atTop (𝓝 y))
    (hc : Tendsto c atTop (𝓝 u)) (hd : Tendsto d atTop (𝓝 v))
    (h : ∀ n, slope (a n) (b n) (c n) (d n)) : slope x y u v :=
  ⟨le_of_tendsto_of_tendsto' (tendsto_const_nhds.min (hb.sub ha)) (hc.sub hd) fun n => (h n).1,
    le_of_tendsto_of_tendsto' (hc.sub hd) (tendsto_const_nhds.max (hb.sub ha)) fun n => (h n).2⟩

theorem observe (ht : t ≤ 1) :
    ⇑((filtration H).predict t (endpoint H)) =ᵐ[μ] obs H t :=
  ((natural H).prediction t (endpoint H)).trans (terminal_condition H ht)

theorem limits (hq : 0 < q) (hq₁ : q ≤ 1) (D : Lp ℝ 2 μ) :
    ∃ u : ℕ → NNReal, (∀ n, u n < q) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n => obs H (u n) ω) atTop (𝓝 (obs H q ω)) ∧
        Tendsto (fun n => (filtration H).predict (u n) D ω) atTop
          (𝓝 ((filtration H).predict q D ω)) := by
  obtain ⟨v,hv,h₀,hv'⟩ := exists_seq_strictMono_tendsto' hq
  have hl (X : Lp ℝ 2 μ) := left_predict H (u := fun n => (v n:ℝ))
    (fun _ _ h => NNReal.coe_le_coe.2 (hv.monotone h)) (fun _ => NNReal.coe_nonneg _)
    ((NNReal.continuous_coe.tendsto q).comp hv') hq₁ X
  obtain ⟨i,hi,hd⟩ := (tendstoInMeasure_of_tendsto_Lp (hl D)).exists_seq_tendsto_ae
  have he := tendstoInMeasure_of_tendsto_Lp ((hl (endpoint H)).comp hi.tendsto_atTop)
  obtain ⟨j,hj,hx⟩ := (he.congr (fun n => observe H ((h₀ (i n)).2.le.trans hq₁))
    (observe H hq₁)).exists_seq_tendsto_ae
  refine ⟨fun n => v (i (j n)),fun _ => (h₀ _).2,?_⟩
  filter_upwards [hx,hd] with ω h₁ h₂
  exact ⟨h₁,h₂.comp hj.tendsto_atTop⟩

theorem pairs_end (hq : 0 < q) (hq₁ : q ≤ 1) (hd : Optimum (natural H) (endpoint H) P D)
    (hs : ∀ u ∈ Ico 0 (q:ℝ), row H D u < capacityAt P.h u) :
    ∀ᵐ w ∂μ.prod μ, slope (obs H q w.1) (obs H q w.2)
      ((filtration H).predict q D w.1) ((filtration H).predict q D w.2) := by
  obtain ⟨u,hu,hl⟩ := limits H hq hq₁ D
  have hpair := fun n => independent_pairs H ((hu n).le.trans hq₁) hd
    (fun s h => hs s ⟨h.1,h.2.trans_lt (NNReal.coe_lt_coe.2 (hu n))⟩)
  filter_upwards [ae_all_iff.2 hpair,
    (measurePreserving_fst (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hl,
    (measurePreserving_snd (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hl] with w hh h₁ h₂
  exact slope_limit h₁.1 h₂.1 h₁.2 h₂.2 hh

end RegularCapacity.Polarization
end
