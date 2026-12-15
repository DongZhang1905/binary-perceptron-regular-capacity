import RegularCapacity.Endpoint.Rates

/-!
# Localization of an integrated test

For an integrable signed function it suffices to test against
continuous compactly supported functions between zero and one.
The approximating positive-set test is built from a continuous
approximation of the function itself in L¹.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Endpoint

open Spectral

open MeasureTheory Filter Topology

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {f : ℝ → ℝ}

def TimeTest (ψ : ℝ → ℝ) :=
  Continuous ψ ∧ HasCompactSupport ψ ∧ ∀ t, ψ t ∈ Set.Icc 0 1

theorem positive_error {ε : ℝ} (he : 0 < ε) (a b : ℝ) :
    max 0 a ≤ clip 0 1 (b/ε)*a + (|a-b|+ε) := by
  have hc := clip_range zero_le_one (b/ε)
  have ha := le_abs_self (a-b)
  have hb := neg_le_abs (a-b)
  apply max_le
  · rcases le_total 0 a with h|h
    · linarith [mul_nonneg hc.1 h,abs_nonneg (a-b)]
    rcases le_total b 0 with h'|h'
    · have hf : clip 0 1 (b/ε) = 0 := max_eq_left
        ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg h' he.le))
      rw [hf]; linarith [abs_nonneg (a-b)]
    linarith [mul_le_mul_of_nonpos_right hc.2 h]
  · rcases le_total a 0 with h|h
    · linarith [mul_le_mul_of_nonpos_right hc.2 h,abs_nonneg (a-b)]
    rcases le_total ε b with h'|h'
    · have hf : clip 0 1 (b/ε) = 1 := by
        rw [clip,min_eq_left ((one_le_div he).mpr h'),max_eq_right zero_le_one]
      rw [hf]; linarith [abs_nonneg (a-b)]
    linarith [mul_nonneg hc.1 h]

theorem localize (hf : Integrable f μ)
    (h : ∀ ψ, TimeTest ψ → (∫ t, ψ t*f t ∂μ) ≤ 0) :
    ∀ᵐ t ∂μ, f t ≤ 0 := by
  have hi : Integrable (fun t => max 0 (f t)) μ := by
    simpa only [max_comm] using hf.pos_part
  have hpos : 0 ≤ᵐ[μ] (fun t => max 0 (f t)) :=
    Eventually.of_forall fun _ => le_max_left _ _
  have hz : (∫ t, max 0 (f t) ∂μ) ≤ 0 := by
    apply le_of_forall_pos_le_add
    intro η hη
    let ε := η/(1+μ.real Set.univ)
    have hc : 0 < 1+μ.real Set.univ := add_pos_of_pos_of_nonneg zero_lt_one measureReal_nonneg
    have he : 0 < ε := div_pos hη hc
    have hsmall : (1+μ.real Set.univ)*ε = η := mul_div_cancel₀ _ hc.ne'
    obtain ⟨g,hg,hd,hc,hg'⟩ := hf.exists_hasCompactSupport_integral_sub_le he
    let ψ := fun t => clip 0 1 (g t/ε)
    have ht : TimeTest ψ := by
      refine ⟨continuous_const.max (continuous_const.min (hc.div_const _)),?_,
        fun t => clip_range zero_le_one _⟩
      exact hg.comp_left (g := fun y => clip 0 (1:ℝ) (y/ε)) (by simp [clip])
    have hψ : Integrable (fun t => ψ t*f t) μ := by
      apply hf.norm.mono' (ht.1.measurable.aestronglyMeasurable.mul hf.1)
      refine Eventually.of_forall fun t => ?_
      rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs,abs_of_nonneg (ht.2.2 t).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (ht.2.2 t).2
    have hsub : Integrable (fun t => |f t-g t|) μ := (hf.sub hg').abs
    have hsum : Integrable (fun t => |f t-g t|+ε) μ := hsub.add (integrable_const ε)
    have hu := integral_mono hi (hψ.add hsum)
      (fun t => positive_error he (f t) (g t))
    simp only [Pi.add_apply] at hu
    rw [integral_add hψ hsum,
      integral_add hsub (integrable_const ε),integral_const,smul_eq_mul] at hu
    simp only [Real.norm_eq_abs] at hd
    linarith only [hu,hd,h ψ ht,hsmall]
  have he := (integral_eq_zero_iff_of_nonneg_ae hpos hi).mp
    (le_antisymm hz (integral_nonneg_of_ae hpos))
  filter_upwards [he] with t ht
  exact le_trans (le_max_right _ _) ht.le

end RegularCapacity.Endpoint
end
