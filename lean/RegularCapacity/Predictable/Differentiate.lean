import RegularCapacity.Predictable.Density
import RegularCapacity.Midpoint.Rates

/-!
# Deducing the almost-everywhere rate inequality from every interval inequality
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Predictable

open MeasureTheory Filter Topology Set


theorem pointwise {L : ℝ → ℝ} {x d : ℝ} (hx : x ∈ Ioo (0:ℝ) 1)
    (hm : MonotoneOn L (Icc 0 1)) (hd : HasDerivAt L d x) : 0 ≤ d := by
  let C := fun t : ℝ => max 0 (min t 1)
  have hb (t : ℝ) : C t ∈ Icc (0:ℝ) 1 :=
    ⟨le_max_left _ _,max_le zero_le_one (min_le_right _ _)⟩
  have hs : Monotone (L ∘ C) := fun a b h =>
    hm (hb a) (hb b) (max_le_max le_rfl (min_le_min h le_rfl))
  refine HasDerivAt.nonneg_of_monotone (x := x) ?_ hs
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  simp only [Function.comp_apply,C,min_eq_left hy.2.le,max_eq_right hy.1.le]

theorem split_tail {f : ℝ → ℝ} (hi : IntervalIntegrable f volume 0 1)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    (∫ x in s..t, f x) + Slack.tail f t = Slack.tail f s :=
  intervalIntegral.integral_add_adjacent_intervals
    (hi.mono_set (by rw [uIcc_of_le hst,uIcc_of_le zero_le_one]; exact Icc_subset_Icc hs ht))
    (hi.mono_set (by rw [uIcc_of_le ht,uIcc_of_le zero_le_one]; exact Icc_subset_Icc (hs.trans hst) le_rfl))

theorem density_le {a : ℝ} {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) (hg : IntervalIntegrable g volume 0 1)
    (h : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 → a*(∫ x in s..t, f x) ≤ ∫ x in s..t, g x) :
    ∀ᵐ x ∂volume, x ∈ Ioo (0:ℝ) 1 → a*f x ≤ g x := by
  have hm : MonotoneOn (fun x => a * Slack.tail f x - Slack.tail g x) (Icc (0:ℝ) 1) := by
    intro s hs t ht hst
    dsimp only
    rw [← split_tail hf hs.1 hst ht.2,← split_tail hg hs.1 hst ht.2]
    linarith only [h s t hs.1 hst ht.2]
  filter_upwards [Slack.tail_deriv_ae hf,Slack.tail_deriv_ae hg] with x h₁ h₂
  intro hx
  have hs : x ∈ Icc (0:ℝ) 1 := ⟨hx.1.le,hx.2.le⟩
  have he := pointwise hx hm (((h₁ hs).const_mul a).sub (h₂ hs))
  linarith

end RegularCapacity.Predictable
end
