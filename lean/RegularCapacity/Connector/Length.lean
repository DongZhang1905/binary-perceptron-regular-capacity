import RegularCapacity.Connector.Append

/-!
# A lower bound from the first arc and an arbitrary martingale completion
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Connector

open MeasureTheory Filter Topology Set
open Columns Flow
open scoped Real
variable {x y r t s : ℝ}
open Retiming
variable {M N R : Law} {a b u : ℝ} {P Q : Columns.Path} {v w : ℝ → ℝ}

theorem floor (hp : Arc P v 0 1) (hs : s ∈ Icc (0:ℝ) 1) {L : ℝ}
    (hl : ∀ t ∈ Ioo 0 s, L ≤ amplitude P v t) : s*L ≤ length P v := by
  have hi : IntegrableOn (amplitude P v) (Ioc (0:ℝ) 1) :=
    (amp_mem P hp.toDensity).integrable (by norm_num)
  have he : Ioo 0 s ⊆ Ioc 0 1 := Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc le_rfl hs.2)
  have h : (∫ _ in Ioo 0 s, L) ≤ ∫ t in Ioo 0 s, amplitude P v t :=
    setIntegral_mono_on (integrable_const _) (hi.mono_set he) measurableSet_Ioo hl
  rw [setIntegral_const,Real.volume_real_Ioo,sub_zero,max_eq_left hs.1,smul_eq_mul] at h
  refine h.trans (setIntegral_mono_set hi (Eventually.of_forall fun t => ?_) (Eventually.of_forall fun _ h => he h))
  exact mul_nonneg (Real.sqrt_nonneg _) (P.range t).1

theorem completion (hs : s ∈ Ico (0:ℝ) 1) (hp : Arc Q v 0 s)
    (hi : ∀ p, Continuous p → (P.state a).eval p = (Q.state 0).eval p)
    (he : Step (Q.state s) (P.state b)) {L : ℝ} (hl : ∀ t ∈ Icc 0 s, L ≤ amplitude Q v t)
    (hs' : Stationary P a b) (hab : a < b) :
    s * L ≤ mass P a b := by
  obtain ⟨J,w,hj,hx,hy⟩ := he.arc hs.2
  have hm : Meets Q J s := fun p hc => (hx p hc).symm
  have hg := append ⟨hs.1,hs.2.le⟩ hm hp hj
  have hc : Connects P (Columns.join hm) (paste s v w) a b := by
    refine ⟨hg,fun p hc => (hi p hc).trans (hm.before hs.1 hc).symm,fun p hc => ?_⟩
    rw [show (Columns.join hm).state 1 = J.state 1 by simp only [Columns.join,ite_eq_left hs.2.le]]
    exact hy p hc
  refine (floor hg ⟨hs.1,hs.2.le⟩ ?_).trans (length_le hs' hab hc)
  intro t ht
  simpa only [amplitude,Columns.Path.h,paste,Columns.join,ite_eq_right ht.2.not_ge,
    ite_eq_right ht.2.not_gt] using hl t (Ioo_subset_Icc_self ht)

end RegularCapacity.Connector
end
