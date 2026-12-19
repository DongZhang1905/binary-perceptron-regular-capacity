import RegularCapacity.Gordon.Matrix
import RegularCapacity.Gaussian.Spectral
import RegularCapacity.Spectral.JointRisk

/-!
# Uniform spectral bounds from the independent Gaussian entry law
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Gordon

open MeasureTheory Filter Topology Set
open ProbabilityTheory Spectral Matrix Gaussian
universe u v w o
variable {ι : Type u} {κ : Type v} {Ω : Type o} [Fintype ι] [Fintype κ] [DecidableEq κ]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {A : Ω → Matrix ι κ ℝ}
  {n R c : ℝ}

def ceiling (R c : ℝ) := max R (level R 1 c)

theorem inputs (ha : Entries μ A n) (hn : 0 < n) (hr : 1 ≤ R) (hc : 0 < c)
    (hj : (Fintype.card κ:ℝ) = n) (hi : (Fintype.card ι:ℝ)/n ≤ R) :
    SpectralInputs μ A (stdGaussian (Space ι κ)) (g n) (h n) n (ceiling R c)
      (rate R) (tail c) :=
  Gaussian.inputs ha hn (zero_lt_one.trans_le hr) hc ((div_le_iff₀ hn).mp hi)
    (hj.trans_le (le_mul_of_one_le_left hn.le hr)) (le_max_right _ _)
    (standard_g hn) (standard_h hn) (minmax ha hn)

theorem traces (hr : 1 ≤ R) (hc : 0 < c) {η : ℝ} (hη : η ∈ Ioc (0:ℝ) (1/2)) :
    ∃ k : ℕ, ∀ ε > 0, ∀ᶠ n : ℝ in atTop,
    ∀ {ι : Type u} {κ : Type v} {Ω : Type o} [Fintype ι] [Fintype κ]
      [DecidableEq ι] [DecidableEq κ] [MeasurableSpace Ω] {μ : Measure Ω}
      [IsProbabilityMeasure μ] {A : Ω → Matrix ι κ ℝ},
      (Fintype.card κ:ℝ) = n → (Fintype.card ι:ℝ)/n ≤ R → Entries μ A n →
      risk μ (fun ω => Bound (A ω) (ceiling R c) ∧
        UniformTraces (A ω) n η (pathGap η/2) ε k) ≤ 4*Real.exp (-4*n) + tail c n := by
  obtain ⟨k,hk⟩ := simultaneous_traces.{u,v,o,max u v}
    (tail_rates (zero_lt_one.trans_le hr) hc) (ceiling R c) hη
  refine ⟨k,fun ε he => ?_⟩
  filter_upwards [hk ε he,eventually_gt_atTop (0:ℝ)] with n hb hn
  intro ι κ Ω _ _ _ _ _ μ _ A hj hi ha
  exact hb hj (hi.trans (le_max_left _ _)) (inputs ha hn hr hc hj hi)

theorem joint (hr : 1 ≤ R) (hc : 0 < c) (L : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ τ > 0, ∀ᶠ n : ℝ in atTop,
    ∀ {ι : Type u} {κ : Type v} {Ω : Type o} [Fintype ι] [Fintype κ]
      [DecidableEq ι] [DecidableEq κ] [MeasurableSpace Ω] {μ : Measure Ω}
      [IsProbabilityMeasure μ] {A : Ω → Matrix ι κ ℝ},
      (Fintype.card κ:ℝ) = n → (Fintype.card ι:ℝ)/n ≤ R → Entries μ A n →
      risk μ (fun ω => UniformJoint.{u,v,w} (A ω) n L τ ε) ≤
        4*Real.exp (-4*n) + tail c n := by
  obtain ⟨τ,hτ,hb⟩ := joint_risk.{u,v,o,max u v,w}
    (tail_rates (zero_lt_one.trans_le hr) hc) (ceiling R c) L he
  refine ⟨τ,hτ,?_⟩
  filter_upwards [hb,eventually_gt_atTop (0:ℝ)] with n h hn
  intro ι κ Ω _ _ _ _ _ μ _ A hj hi ha
  exact h hj (hi.trans (le_max_left _ _)) (inputs ha hn hr hc hj hi)

end RegularCapacity.Gordon
end
