import RegularCapacity.Retiming.Replace

/-!
# Local optimality of the mixed column budget on any slack interval
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Retiming

open MeasureTheory Filter Topology Set
open Columns Projection
variable {a b l r x y θ : ℝ} {v w : ℝ → ℝ} {P Q : Columns.Path}
open Remaining Bridge Tightness ProbabilityTheory RegularCapacity.Positive
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {B : NNReal → Ω → ℝ} {D : Lp ℝ 2 μ}
variable (H : IsPreBrownianReal B μ)

theorem optimum_budget (hd : Optimum (natural H) (endpoint H) P D)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (h : Alternative P Q v a b) (hθ : θ ∈ Ioo (0:ℝ) 1)
    (hs : ∀ x ∈ Icc a b, row H D x+3*θ ≤ capacityAt P.h x) :
    (∫ z in Ioc a b, gain P Q h.toDensity hθ z) ≤ spent P a b := by
  by_contra! hg
  obtain ⟨R,hR⟩ := replacement h hθ hd.full ha hab hb
  have he := new_tail h hθ hd.full ha hab hb hR (left_mem_Icc.2 hab)
  rw [(clock_change h hθ hd.full ha hab hb).start] at he
  have h₀ : capacityAt P.h a < capacityAt R.h a := by
    rw [he,split_at P hab hb]
    exact add_lt_add_left hg _
  have hl : ∀ r ≤ a, capacityAt P.h r < capacityAt R.h r := by
    intro r hr
    rw [hR.prefix hr (hab.trans hb),split_at P hr (hab.trans hb)]
    exact add_lt_add_right h₀ _
  have hi : Optimum (natural H) (endpoint H) R D := by
    refine ⟨hR.full,hd.terminal,hd.admissible.1.trans (hl 0 ha).le,?_⟩
    intro r hr
    have hh := hd.admissible.2 r hr
    rcases le_total r a with h'|h'
    · exact hh.trans (hl r h').le
    rcases le_total b r with h''|h''
    · rwa [hR.tail h'']
    change row H D r ≤ capacityAt R.h r
    linarith only [hs r ⟨h',h''⟩,interior_loss h hθ hd.full ha hab hb hR (y := r) ⟨h',h''⟩]
  exact (hl 0 ha).ne ((hd.total H (revealed H) (endpoint_ae H)).symm.trans
    (hi.total H (revealed H) (endpoint_ae H)))

theorem local_optimum (hd : Optimum (natural H) (endpoint H) P D)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hs : ∀ x ∈ Icc a b, row H D x < capacityAt P.h x) :
    ∃ θ : ℝ, ∃ hθ : θ ∈ Ioo (0:ℝ) 1, ∀ (Q : Columns.Path) (v : ℝ → ℝ)
      (h : Alternative P Q v a b), (∫ z in Ioc a b, gain P Q h.toDensity hθ z) ≤ spent P a b := by
  obtain ⟨ε,hε,he⟩ := Bridge.uniform (Bridge.continuous H hd) (capacity_continuous P) ha hab hb hs
  let θ := min (ε/3) (1/2)
  have hp : 0 < θ := by dsimp [θ];positivity
  have hv : θ ≤ 1/2 := min_le_right _ _
  have hθ : θ ∈ Ioo (0:ℝ) 1 := ⟨hp,by linarith⟩
  refine ⟨θ,hθ,fun Q v h => optimum_budget H hd ha hab hb h hθ ?_⟩
  intro x hx
  exact le_trans (add_le_add le_rfl (show 3*θ ≤ ε by linarith [show θ ≤ ε/3 from min_le_left _ _]))
    (he x hx)

end RegularCapacity.Retiming
end
