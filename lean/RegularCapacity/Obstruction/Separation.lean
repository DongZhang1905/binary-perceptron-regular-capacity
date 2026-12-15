import RegularCapacity.Obstruction.Uniform
import RegularCapacity.Obstruction.Rate

/-!
# Exponential separation for every admissible output
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Obstruction

open Matrix MeasureTheory Filter Topology
open Spectral

variable {C : Experiment → Prop} {a b : ℝ}

/-- At the finite level, the conclusion concerns the unprojected output. -/
def Separated (C : Experiment → Prop) (a b c : ℝ) (N : ℕ) :=
  ∀ e, C e → N ≤ e.n → |e.aspect-a| ≤ b →
    e.μ.real {ω | e.rawCost ω ≤ 2*b} ≤ 2*Real.exp (-(c*e.n/(1+e.L^2)))

theorem lower_event (e : Experiment) (hb : 0 < b) {d : ℝ}
    (h : Centered e.μ e.rawCost e.width d) (hd : 4*b < d) :
    e.μ.real {ω | e.rawCost ω ≤ 2*b} ≤ tail (2*b*√e.n/modulus e.m e.n e.L) := by
  have hk := modulus_pos e.m_pos e.n_pos e.nonneg
  have hn := e.n_pos
  let u := 2*b*√e.n/modulus e.m e.n e.L
  have hu : 0 < u := by dsimp [u]; positivity
  have he : u*e.width = 2*b := by
    rw [Experiment.width,scale_eq e.m e.L hn]
    dsimp [u]
    field_simp
  apply le_trans _ (h u hu)
  refine measureReal_mono ?_
  intro ω hω hh
  change e.rawCost ω ≤ 2*b at hω
  rw [he] at hh
  linarith [neg_le_abs (e.rawCost ω-d)]

/-- Uniform separation with the same constant for the aspect window
and cost threshold. C can contain all deterministic Lipschitz maps. -/
theorem uniform_separation (ha : 0 < a) (h : Excluded C a)
    (hD : ∀ e, C e → Concentration e.μ e.D e.n) :
    ∃ b > 0, ∃ c > 0, ∃ N : ℕ, Separated C a b c N := by
  obtain ⟨b,hb,hs,N,hN⟩ := centers_away ha h
  refine ⟨b,hb,rate a b,rate_pos ha hb,N,fun e he hn he' => ?_⟩
  by_cases hl : e.ratio ≤ b
  · obtain ⟨d,hd⟩ := e.concentrated (hD e he)
    have hlow : a/2 ≤ e.aspect := by linarith [neg_le_abs (e.aspect-a)]
    exact (lower_event e hb hd (hN e he hn he' hl d hd)).trans
      (narrow_tail ha e.m_pos e.n_pos hlow e.nonneg b)
  · exact measureReal_le_one.trans (large_tail e.n_pos hb (lt_of_not_ge hl) a)

end RegularCapacity.Obstruction
end
