import RegularCapacity.Vendor.SLT.CoveringNumber

/-!
# Quarter-nets in Euclidean balls of arbitrary finite index type
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Gaussian

open MeasureTheory Filter Topology Set


abbrev Space (ι : Type*) [Fintype ι] := EuclideanSpace ℝ ι

structure Cover (ι : Type*) [Fintype ι] where
  points : Finset (Space ι)
  inside : ∀ x ∈ points, ‖x‖ ≤ 1
  close : ∀ y, ‖y‖ ≤ 1 → ∃ x ∈ points, ‖y-x‖ ≤ 1/4
  size : (points.card : ℝ) ≤ 17 ^ Fintype.card ι

theorem cover (ι : Type*) [Fintype ι] : Nonempty (Cover ι) := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl h =>
    refine ⟨{points := {0},inside := ?_,close := ?_,size := ?_}⟩
    · simp
    · intro y _
      exact ⟨0,Finset.mem_singleton_self _,by rw [Subsingleton.elim y (0 : Space ι)]; norm_num⟩
    · simp
  | inr h =>
    let B := euclideanBall 1 (ι := ι)
    have hb : TotallyBounded B := euclideanBall_totallyBounded 1
    have hs : B.Nonempty := ⟨0,by simp [B,euclideanBall]⟩
    obtain ⟨S,hn,hb',hc⟩ := exists_enet_subset_from_half (by norm_num : (0:ℝ)<1/4) hb hs
    refine ⟨{points := S,inside := ?_,close := ?_,size := ?_}⟩
    · intro x hx
      simpa [B,euclideanBall] using hb' hx
    · intro y hy
      obtain ⟨x,hx⟩ := mem_iUnion.mp (hn (show y ∈ B by simpa [B,euclideanBall] using hy))
      obtain ⟨ha,hz⟩ := mem_iUnion.mp hx
      exact ⟨x,ha,by simpa only [Metric.mem_closedBall,dist_eq_norm] using hz⟩
    · have he : 0 < (1/4:ℝ)/2 := by norm_num
      have ht := ne_top_of_lt (coveringNumber_lt_top_of_totallyBounded he hb)
      have hw : S.card ≤ (coveringNumber _ B).untop ht := by
        rw [← WithTop.coe_le_coe,WithTop.coe_untop]
        exact hc
      have h' := coveringNumber_euclideanBall_le (ι := ι) (R := 1) zero_le_one he
      rw [show (1+2*1/((1/4:ℝ)/2)) = 17 by norm_num] at h'
      exact le_trans (Nat.cast_le.mpr hw) h'

end RegularCapacity.Gaussian
end
