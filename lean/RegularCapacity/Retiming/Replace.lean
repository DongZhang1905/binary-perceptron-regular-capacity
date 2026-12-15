import RegularCapacity.Retiming.Budget

/-!
# Construction and quantitative bounds for an interior replacement
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Retiming

open MeasureTheory Filter Topology Set
open Columns Projection
variable {a b l r x y θ : ℝ} {v w : ℝ → ℝ} {P Q : Columns.Path}
variable {T : ℝ ≃o ℝ}

structure Alternative (P Q : Columns.Path) (v : ℝ → ℝ) (a b : ℝ) : Prop extends Arc Q v a b where
  left : Meets P Q a
  right : Meets Q P b

variable (h : Alternative P Q v a b) (hθ : θ ∈ Ioo (0:ℝ) 1)
include h hθ

def candidate (P Q : Columns.Path) (hv : Density v a b) (hθ : θ ∈ Ioo (0:ℝ) 1) :=
  reindex (mixed P Q hv hθ) (clock hv hθ)

theorem clock_change (hp : Full P) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Change (speed θ v) a b (clock h.toDensity hθ) :=
  change _ _ (h.toArc.total hab hp ⟨ha,hab.trans hb⟩ ⟨ha.trans hab,hb⟩ h.left h.right)

theorem replacement (hp : Full P) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∃ R, Patch P (candidate P Q h.toDensity hθ) R a b := by
  have hc := clock_change h hθ hp ha hab hb
  have hf := mix_arc h.toDensity hθ (subinterval hp ha hb) h.toArc
  apply splice hp ha hab hb _ _ (normalize hf hc)
  · intro f hm
    have he := (clock h.toDensity hθ).symm_apply_eq.2 hc.start.symm
    simp only [reindex,he,mixed,Law.mix_eval _ _ _ hm,← h.left _ hm]
    ring
  intro f hm
  have he := (clock h.toDensity hθ).symm_apply_eq.2 hc.finish.symm
  simp only [reindex,he,mixed,Law.mix_eval _ _ _ hm,h.right _ hm]
  ring

variable {R : Columns.Path}

theorem new_tail (hp : Full P) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hR : Patch P (candidate P Q h.toDensity hθ) R a b) (hx : x ∈ Icc a b) :
    capacityAt R.h (clock h.toDensity hθ x) =
      (∫ z in Ioc x b, gain P Q h.toDensity hθ z)+capacityAt P.h b := by
  have hc := clock_change h hθ hp ha hab hb
  have hs := score_reindex (mixed P Q h.toDensity hθ) hc hx.1 le_rfl
  rw [hc.finish] at hs
  have hm : clock h.toDensity hθ x ∈ Icc a b := by
    exact ⟨hc.start.ge.trans ((clock _ _).monotone hx.1),
      ((clock _ _).monotone hx.2).trans hc.finish.le⟩
  rw [hR.inside hm hb]
  exact congrArg (· + capacityAt P.h b) hs

theorem interior_loss (hp : Full P) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hR : Patch P (candidate P Q h.toDensity hθ) R a b) (hy : y ∈ Icc a b) :
    capacityAt P.h y ≤ capacityAt R.h y+3*θ := by
  have hc := clock_change h hθ hp ha hab hb
  let x := (clock h.toDensity hθ).symm y
  have hx : x ∈ Icc a b := inverse hc hy
  have he : clock h.toDensity hθ x = y := (clock _ _).apply_symm_apply _
  have h₁ := close h.toDensity hθ ha hb hx
  have h₂ := new_tail h hθ hp ha hab hb hR hx
  rw [he] at h₁ h₂
  have hm : max 0 (x-y) ≤ θ := max_le hθ.1.le h₁
  have hi := capacity_lipschitz P (hy.2.trans hb) (hx.2.trans hb)
  rw [split_at P hx.2 hb] at hi
  linarith only [hi,hm,h₂,spent_bound P Q h.toDensity hθ ha hb hx]

end RegularCapacity.Retiming
end
