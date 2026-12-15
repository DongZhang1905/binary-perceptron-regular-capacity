import RegularCapacity.Brownian.Initial

/-!
# Right continuity from the midpoint inequality on open slack intervals
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Bridge

open MeasureTheory Filter Topology Set
open Projection

theorem capacity_continuous (P : Columns.Path) : ContinuousOn (capacityAt P.h) (Icc 0 1) := by
  have h := intervalIntegral.continuous_primitive (μ := volume) (f := fun t => P.h t^2)
    (fun a b => ⟨P.integrable_sq a b,P.integrable_sq b a⟩) 1
  refine h.neg.continuousOn.congr ?_
  intro t ht
  simp only [capacityAt,Pi.neg_apply,← intervalIntegral.integral_symm,intervalIntegral.integral_of_le ht.2]

/-- The condition is tested on an open interval. In particular it does
not assume slack, or even continuity of the row error, at its endpoints. -/
def OpenMidpoint (b c : ℝ → ℝ) : Prop :=
  ∀ x z : ℝ, 0 ≤ x → x < z → z ≤ 1 →
    (∃ ε > 0, ∀ y ∈ Ioo x z, b y + ε ≤ c y) →
      b x + b z ≤ 2*b ((x+z)/2)

variable {b c : ℝ → ℝ}

theorem right_eq (hb : Antitone b) (hc : ContinuousOn c (Icc 0 1))
    (h : OpenMidpoint b c) {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) (hf : b x ≤ c x) :
    Function.rightLim b x = b x := by
  let L := Function.rightLim b x
  refine le_antisymm (hb.rightLim_le le_rfl) (le_of_not_gt ?_)
  intro hd
  have hl : L < c x := hd.trans_le hf
  obtain ⟨e,he,he'⟩ := exists_between hl
  have hct : Tendsto c (𝓝[>] x) (𝓝 (c x)) :=
    (hc x ⟨hx.1,hx.2.le⟩).tendsto.mono_left
      (le_inf nhdsWithin_le_nhds <| le_principal_iff.2 (mem_of_superset (Ioc_mem_nhdsGT hx.2)
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc hx.1 le_rfl))))
  obtain ⟨u,hu,hs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (hct.eventually_const_lt he')
  have hw : b x+L ≤ 2*L := by
    apply le_of_tendsto ((tendsto_const_nhds (x := b x)).add (hb.tendsto_rightLim x))
    filter_upwards [Ioc_mem_nhdsGT hx.2,Ioc_mem_nhdsGT (show x < u from hu)] with z hz hzu
    have hv : ∀ y ∈ Ioo x z, b y + (e-L) ≤ c y := by
      intro y hy
      have hg : e < c y := hs ⟨hy.1,hy.2.le.trans hzu.2⟩
      have hk : b y ≤ L := hb.le_rightLim hy.1
      linarith
    apply (h x z hx.1 hz.1 hz.2 ⟨e-L,sub_pos.2 he,hv⟩).trans
    exact mul_le_mul_of_nonneg_left (hb.le_rightLim (show x < (x+z)/2 by linarith [hz.1]))
      (by norm_num)
  change L < b x at hd
  linarith

end RegularCapacity.Bridge
end
