import RegularCapacity.Bridge.Single

/-!
# Closing a slack interval by Brownian inversion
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

omit [IsProbabilityMeasure μ] in
theorem approx_zero {V : Lp ℝ 2 μ} {U W : ℕ → Lp ℝ 2 μ}
    (hu : Tendsto U atTop (𝓝 V)) (hw : Tendsto W atTop (𝓝 V))
    (h : ∀ n, ∃ Y : Lp ℝ 2 μ, Single H q Y ∧ ‖U n-Y‖^2 = ‖U n-W n‖^2) :
    Single H q V := by
  let F := (snapshot (obs_meas H q).comap_le).past μ
  have he : ‖F.residual 0 V‖ ≤ 0 := by
    have hl := ((tendsto_const_nhds (x := V)).sub hu).norm.add (hu.sub hw).norm
    rw [sub_self,norm_zero,add_zero] at hl
    apply ge_of_tendsto' hl
    intro n
    obtain ⟨Y,hy,he⟩ := h n
    have hm : Y ∈ F.space 0 := mem_lpMeas_iff_aestronglyMeasurable.2 hy
    refine (best F 0 V Y hm).trans ((norm_sub_le_norm_sub_add_norm_sub V (U n) Y).trans ?_)
    exact add_le_add le_rfl (le_of_sq_le_sq he.le (norm_nonneg _))
  have hV : V = F.predict 0 V := sub_eq_zero.mp (norm_le_zero_iff.mp he)
  rw [hV]
  exact mem_lpMeas_iff_aestronglyMeasurable.mp (predict_mem F 0 V)

theorem single_limit (hq : 0 < q) (hq₁ : q ≤ 1)
    (h : ∀ t : NNReal, 0 < t → t < q → Single H t ((filtration H).predict t D)) :
    Single H q ((filtration H).predict q D) := by
  obtain ⟨v,hv,h₀,hv'⟩ := exists_seq_strictMono_tendsto' hq
  have hu : Tendsto (fun n => (v n:ℝ)) atTop (𝓝 (q:ℝ)) :=
    (NNReal.continuous_coe.tendsto q).comp hv'
  have ht := left_predict H (u := fun n => (v n:ℝ))
    (fun _ _ hh => NNReal.coe_le_coe.2 (hv.monotone hh)) (fun _ => NNReal.coe_nonneg _) hu hq₁ D
  have hq' := NNReal.coe_pos.2 hq
  have hl : Tendsto (fun n => ((v n^2/q:NNReal):ℝ)) atTop (𝓝 (q:ℝ)) := by
    simp only [NNReal.coe_div,NNReal.coe_pow]
    simpa only [show (q:ℝ)^2/q = q by field_simp] using (hu.pow 2).div_const (q:ℝ)
  have hs := left_predict H (u := fun n => ((v n^2/q:NNReal):ℝ))
    (fun _ _ hh => NNReal.coe_le_coe.2
      (div_le_div_of_nonneg_right (hv.monotone.pow_const 2 hh) (by positivity)))
    (fun _ => NNReal.coe_nonneg _) hl hq₁ D
  apply approx_zero H ht hs
  intro n
  obtain ⟨hp,hl⟩ := h₀ n
  have hlt : v n^2/q < q := (div_lt_iff₀ hq).2 (by rw [← sq]; exact pow_lt_pow_left₀ hl hp.le two_ne_zero)
  exact inversion_approx H hp hq (h _ hp hl) (h _ (by positivity) hlt)

/-- No strict inequality at the endpoint itself is required. -/
theorem single_end (hd : Optimum (natural H) (endpoint H) P D)
    (hq : 0 < q) (hq₁ : q ≤ 1) (hs : ∀ u ∈ Ico 0 (q:ℝ), row H D u < capacityAt P.h u) :
    Single H q ((filtration H).predict q D) := by
  apply single_limit H hq hq₁
  intro t _ ht
  exact single_before H hd (ht.le.trans hq₁)
    (fun u hu => hs u ⟨hu.1,hu.2.trans_lt (NNReal.coe_lt_coe.2 ht)⟩)

end RegularCapacity.Bridge
end
