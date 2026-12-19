import RegularCapacity.Midpoint.Rates

/-!
# One pair of monotone representatives on the entire interval before contact
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Carry

open MeasureTheory Filter Topology Set


open Slack

variable {B C : ℝ → ℝ} {Q : ℝ}

theorem convex_before (h : Costs B C) (ht : Transition (C-B) Q) :
    ConvexOn ℝ (Ioo 0 Q) (-B) ∧ ConvexOn ℝ (Ioo 0 Q) C := by
  have hr {x y z : ℝ} (hx : x ∈ Ioo 0 Q) (hz : z ∈ Ioo 0 Q) (hxy : x < y) (hyz : y < z) :=
    h.rates x y z hx.1.le hxy hyz (hz.2.le.trans ht.range.2) (fun u hu =>
      sub_pos.mp (ht.before u ⟨hx.1.le.trans hu.1,hu.2.trans_lt hz.2⟩))
  constructor
  · apply convexOn_of_slope_mono_adjacent (convex_Ioo _ _)
    intro x y z hx hz hxy hyz
    simp only [Pi.neg_apply,neg_sub_neg]
    exact (hr hx hz hxy hyz).1
  apply convexOn_of_slope_mono_adjacent (convex_Ioo _ _)
  intro x y z hx hz hxy hyz
  have hh := neg_le_neg (hr hx hz hxy hyz).2
  simpa only [avg,← neg_div,neg_sub] using hh

def bVersion (B : ℝ → ℝ) (x : ℝ) := derivWithin (-B) (Ioi x) x

def cVersion (C : ℝ → ℝ) (x : ℝ) := -derivWithin C (Ioi x) x

theorem monotone (h : Costs B C) (ht : Transition (C-B) Q) :
    MonotoneOn (bVersion B) (Ioo 0 Q) ∧ AntitoneOn (cVersion C) (Ioo 0 Q) := by
  obtain ⟨hb,hc⟩ := convex_before h ht
  have hm := hb.monotoneOn_rightDeriv
  have hn := hc.monotoneOn_rightDeriv
  rw [isOpen_Ioo.interior_eq] at hm hn
  exact ⟨hm, fun _ hx _ hy hxy => neg_le_neg (hn hx hy hxy)⟩

theorem agree {x b c : ℝ} (hb : HasDerivAt B (-b) x) (hc : HasDerivAt C (-c) x) :
    bVersion B x = b ∧ cVersion C x = c := by
  rw [bVersion,cVersion,hb.neg.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi _),
    hc.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi _),neg_neg,neg_neg]
  exact ⟨rfl,rfl⟩

end RegularCapacity.Carry
end
