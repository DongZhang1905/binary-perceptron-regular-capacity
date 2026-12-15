import RegularCapacity.Bridge.RightLimit

/-!
# From midpoint inequalities to arbitrary adjacent intervals
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Bridge

open MeasureTheory Filter Topology Set


variable {f b c : ℝ → ℝ} {x y z : ℝ}

/-- If an interior maximum were positive, reflect the nearer endpoint
about the maximizer. The reflection would have an even larger value. -/
theorem maximum (hxz : x ≤ z) (hf : ContinuousOn f (Icc x z))
    (hx : f x = 0) (hz : f z = 0)
    (hm : ∀ a d : ℝ, x ≤ a → a < d → d ≤ z → 2*f ((a+d)/2) ≤ f a + f d) :
    ∀ y ∈ Icc x z, f y ≤ 0 := by
  obtain ⟨t,ht,hu⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hxz) hf
  intro y hy
  apply (show f y ≤ f t from hu hy).trans
  rcases ht.1.eq_or_lt with he|hl
  · exact (he ▸ hx : f t = 0).le
  rcases ht.2.eq_or_lt with he|hr
  · exact (he.symm ▸ hz : f t = 0).le
  rcases le_total (2*t-x) z with h|h
  · have hh := hm x (2*t-x) le_rfl (by linarith) h
    rw [show (x+(2*t-x))/2 = t by ring,hx] at hh
    have hc : f (2*t-x) ≤ f t := hu ⟨by linarith,h⟩
    linarith
  have hh := hm (2*t-z) z (by linarith) (by linarith) le_rfl
  rw [show (2*t-z+z)/2 = t by ring,hz] at hh
  have hc : f (2*t-z) ≤ f t := hu ⟨by linarith,by linarith⟩
  linarith

theorem avg_le (hb : ContinuousOn b (Icc x z)) (hxy : x < y) (hyz : y < z)
    (hm : ∀ a d : ℝ, x ≤ a → a < d → d ≤ z → b a+b d ≤ 2*b ((a+d)/2)) :
    Slack.avg b x y ≤ Slack.avg b y z := by
  let f := fun t => (z-t)*b x+(t-x)*b z-(z-x)*b t
  have hf : ContinuousOn f (Icc x z) :=
    (((continuousOn_const.sub continuousOn_id).mul continuousOn_const).add
      ((continuousOn_id.sub continuousOn_const).mul continuousOn_const)).sub
      (continuousOn_const.mul hb)
  have h : f y ≤ 0 := by
    apply maximum (hxy.trans hyz).le hf (by simp [f]) (by simp [f]) _ y ⟨hxy.le,hyz.le⟩
    intro a d ha had hd
    dsimp [f]
    linarith only [mul_le_mul_of_nonneg_left (hm a d ha had hd) (sub_nonneg.mpr (hxy.trans hyz).le)]
  dsimp [f] at h
  rw [Slack.avg,Slack.avg,div_le_div_iff₀ (sub_pos.2 hxy) (sub_pos.2 hyz)]
  linarith only [h]

theorem uniform (hb : ContinuousOn b (Icc 0 1)) (hc : ContinuousOn c (Icc 0 1))
    (hx : 0 ≤ x) (hxz : x ≤ z) (hz : z ≤ 1)
    (h : ∀ t ∈ Icc x z, b t < c t) :
    ∃ ε > 0, ∀ t ∈ Icc x z, b t + ε ≤ c t := by
  obtain ⟨t,ht,hl⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hxz)
    ((hc.sub hb).mono (Icc_subset_Icc hx hz))
  refine ⟨c t-b t,sub_pos.mpr (h t ht),?_⟩
  intro s hs
  have hi : c t-b t ≤ c s-b s := hl hs
  linarith

theorem local_avg (hb : ContinuousOn b (Icc 0 1)) (hc : ContinuousOn c (Icc 0 1))
    (hm : OpenMidpoint b c) (hx : 0 ≤ x) (hxy : x < y) (hyz : y < z) (hz : z ≤ 1)
    (h : ∀ t ∈ Icc x z, b t < c t) : Slack.avg b x y ≤ Slack.avg b y z := by
  obtain ⟨ε,he,hh⟩ := uniform hb hc hx (hxy.trans hyz).le hz h
  apply avg_le (hb.mono (Icc_subset_Icc hx hz)) hxy hyz
  intro a d ha had hd
  exact hm a d (hx.trans ha) had (hd.trans hz)
    ⟨ε,he,fun t ht => hh t ⟨ha.trans ht.1.le,ht.2.le.trans hd⟩⟩

end RegularCapacity.Bridge
end
