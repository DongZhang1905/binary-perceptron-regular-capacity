import RegularCapacity.Gaussian.OperatorTail
import RegularCapacity.Gaussian.Concentration

/-!
# Gaussian spectral inputs from the comparison and scaled coordinate laws
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Gaussian

open MeasureTheory Filter Topology Set
open ProbabilityTheory Matrix Spectral
open Smoothing (normal)
open scoped Real
variable {ι κ Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {n K R ε : ℝ} {d : ℕ}
variable [Fintype ι] [Fintype κ] {A : Ω → Matrix ι κ ℝ}
variable {σ : NNReal} {u c : ℝ}

variable {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ}
variable {g : Ξ → ι → ℝ} {h : Ξ → κ → ℝ} {M : ℝ}

theorem tail_rates (hr : 0 < R) (hc : 0 < c) : TailRates (rate R) (tail c) :=
  rates hr (tail_limit hc)

variable [DecidableEq κ]

theorem inputs [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ha : Entries μ A n) (hn : 0 < n) (hr : 0 < R) (hc : 0 < c)
    (hi : (Fintype.card ι:ℝ) ≤ R*n) (hj : (Fintype.card κ:ℝ) ≤ R*n)
    (hk : level R 1 c ≤ M)
    (hg : Standard ν (fun i ω => √n*g ω i)) (hh : Standard ν (fun j ω => √n*h ω j))
    (hcmp : MinMax μ A ν g h n) :
    SpectralInputs μ A ν g h n M (rate R) (tail c) :=
  spectral_of_comparison ha hn hr hi hj hg hh hcmp (ha.concentration hn)
    (ha.sub.operator hn hr zero_lt_one hc hi hj hk)

variable [DecidableEq ι]

theorem traces (hr : 0 < R) (hc : 0 < c) (hk : level R 1 c ≤ M)
    {η : ℝ} (hp : η ∈ Ioc (0:ℝ) (1/2)) :
    ∃ k : ℕ, ∀ ε > 0, ∀ᶠ n : ℝ in atTop,
    ∀ {ι κ Ω Ξ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
      [MeasurableSpace Ω] [MeasurableSpace Ξ] {μ : Measure Ω} {ν : Measure Ξ}
      [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      {A : Ω → Matrix ι κ ℝ} {g : Ξ → ι → ℝ} {h : Ξ → κ → ℝ},
      (Fintype.card κ : ℝ) = n → (Fintype.card ι : ℝ)/n ≤ M →
      (Fintype.card ι:ℝ) ≤ R*n → (Fintype.card κ:ℝ) ≤ R*n →
      Entries μ A n → Standard ν (fun i ω => √n*g ω i) → Standard ν (fun j ω => √n*h ω j) →
      MinMax μ A ν g h n →
      risk μ (fun ω => Bound (A ω) M ∧
        UniformTraces (A ω) n η (pathGap η/2) ε k) ≤ 4*Real.exp (-4*n) + tail c n := by
  obtain ⟨k,hk'⟩ := simultaneous_traces (tail_rates hr hc) M hp
  refine ⟨k,fun ε he => ?_⟩
  filter_upwards [hk' ε he,eventually_gt_atTop (0:ℝ)] with n h hn
  intro ι κ Ω Ξ _ _ _ _ _ _ μ ν _ _ A g g' hj hm hi hl ha hg hh hcmp
  exact h hj hm (inputs ha hn hr hc hi hl hk hg hh hcmp)

end RegularCapacity.Gaussian
end
