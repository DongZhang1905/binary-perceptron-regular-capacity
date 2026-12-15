import RegularCapacity.Variance.Rates
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Almost-everywhere rates on both sides of the transition

Lebesgue differentiation identifies the derivative of the integral slack.
The almost-everywhere set is chosen before the location of the switch.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Slack

open Set MeasureTheory

variable {f b c : ℝ → ℝ}

theorem tail_deriv_ae (hf : IntervalIntegrable f volume 0 1) :
    ∀ᵐ x ∂volume, x ∈ Icc (0 : ℝ) 1 → HasDerivAt (tail f) (-f x) x := by
  have he := hf.ae_hasDerivAt_integral
  rw [uIcc_of_le zero_le_one] at he
  apply he.mono
  intro x hx h
  have hd := (hx h 1 (right_mem_Icc.mpr zero_le_one)).neg
  have eq : tail f = fun t => -(∫ u in (1 : ℝ)..t, f u) :=
    funext fun t => intervalIntegral.integral_symm 1 t
  rw [eq]
  exact hd

theorem Rates.slack_deriv (h : Rates b c) :
    ∀ᵐ x ∂volume, x ∈ Icc (0 : ℝ) 1 →
      HasDerivAt (tail c - tail b) (b x - c x) x := by
  apply ((tail_deriv_ae h.intC).and (tail_deriv_ae h.intB)).mono
  intro x hx hxx
  have hd := (hx.1 hxx).sub (hx.2 hxx)
  rw [show -c x - -b x = b x - c x by ring] at hd
  exact hd

theorem Rates.switch_with_rates (h : Rates b c)
    (hw : ∀ s ∈ Ico (0 : ℝ) 1, IntervalIntegrable (weighted c) volume s 1)
    (he : ∀ s ∈ Ico (0 : ℝ) 1, tail (weighted c) s ≤ 2 * Real.binEntropy ((1-s)/2)) :
    ∃! Q, (Q ∈ Ioo (0 : ℝ) 1 ∧ Transition (tail c - tail b) Q) ∧
      ∀ᵐ x ∂volume, (x ∈ Ioo (0 : ℝ) Q → b x < c x) ∧ (x ∈ Ioo Q 1 → b x = c x) := by
  obtain ⟨q,⟨hq,tr⟩,unique⟩ := h.single_switch hw he
  refine ⟨q,⟨⟨hq,tr⟩,?_⟩,fun r hr => unique r hr.1⟩
  apply h.slack_deriv.mono
  intro x hd
  constructor
  · intro hx
    exact tr.rates_before h.costs.profile hx (hd ⟨hx.1.le,hx.2.le.trans hq.2.le⟩)
  · intro hx
    exact tr.rates_after hx (hd ⟨hq.1.le.trans hx.1.le,hx.2.le⟩)

end RegularCapacity.Slack
end
