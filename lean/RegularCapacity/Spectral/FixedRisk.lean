import RegularCapacity.Spectral.Interpolation

/-!
# A single simultaneous estimate for each deterministic pair

The tolerances, time grid and minimum size precede the dimensions,
the distribution, and the weights. The comparison and quadratic-form
tails are the only Gaussian inputs besides the operator norm event.
There is no independence hypothesis about any event involving the
full inverse.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Spectral

open Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable [DecidableEq ι] [DecidableEq κ]

open MeasureTheory

structure FixedGood (A : Matrix ι κ ℝ) (n η M δ : ℝ) (B : κ → ℝ) (r : ι → ℝ) : Prop where
  norm : Bound A M
  gap : Gap (whiten A n B r) (pathGap η)
  estimates : ∀ c ∈ Set.Ioc (0 : ℝ) (pathGap η), ∀ s : Spectrum (whiten A n B r),
      TraceEstimates A n c δ 0 B r s

/-- The bounds p, q and z are respectively for the comparison moments,
the single-vector quadratic form tests and the operator norm. -/
def fixedRisk (m n : ℝ) (s : Finset ℝ) (p q z : ℝ) :=
  z + (s.card*(1+m)*(8*p) + s.card*((m+n)*q))

variable {η δ : ℝ}

theorem fixed_risk (M : ℝ) (hp : η ∈ Set.Ioc (0 : ℝ) (1/2)) (hd : 0 < δ) :
    ∃ ε > 0, ∃ s : Finset ℝ, ∃ N : ℝ, ∀ {ι κ Ω Ξ : Type*} [Fintype ι] [Fintype κ]
      [DecidableEq ι] [DecidableEq κ] [MeasurableSpace Ω] [MeasurableSpace Ξ]
      {μ : Measure Ω} {ν : Measure Ξ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      {A : Ω → Matrix ι κ ℝ} {g : Ξ → ι → ℝ} {h : Ξ → κ → ℝ}
      {n p q z : ℝ} {B : κ → ℝ} {r : ι → ℝ},
      0 < n → N ≤ n → (Fintype.card κ : ℝ) = n → (Fintype.card ι : ℝ)/n ≤ M →
      Admissible n η B r → 0 ≤ q →
      ComparisonInputs μ A ν g h n η p →
      EntryTails μ A n (fixedBudget η (pathGap η) M) ε q →
      risk μ (fun ω => Bound (A ω) M) ≤ z →
      risk μ (fun ω => FixedGood (A ω) n η M δ B r) ≤
        fixedRisk (Fintype.card ι) n s p q z := by
  obtain ⟨ε,he,htrace⟩ := fixed_traces hp hd
  have hg := gordonGap_pos hp.1
  have hgap := pathGap_pos hp.1
  obtain ⟨d,hpos,h₁,h₂⟩ := small_mesh (M*(1/η^2)) (deletionModulus η (pathGap η) M)
    (by positivity : 0 < gordonGap η/8) (half_pos he)
  obtain ⟨s,hs⟩ := time_mesh hpos
  let U := fixedBudget η (pathGap η) M
  let N := max ((1/η^2)/(gordonGap η/8)) ((2*√U)/ε)
  refine ⟨ε/2,half_pos he,s,N,?_⟩
  intro ι κ Ω Ξ _ _ _ _ _ _ μ ν _ _ A g h n p q z B r hn hN hcard hm had hq cmp tail op
  have hm' : 0 ≤ M := (by positivity : 0 ≤ (Fintype.card ι : ℝ)/n).trans hm
  have hsmall : 2*√U/n ≤ ε := by
    rw [div_le_iff₀ hn,mul_comm ε n]
    exact (div_le_iff₀ he).mp (le_trans (le_max_right _ _) hN)
  have hN' : 1/n*(1/η^2) ≤ gordonGap η/8 := by
    rw [one_div n,inv_mul_eq_div,div_le_iff₀ hn,mul_comm]
    exact (div_le_iff₀ (by positivity)).mp (le_trans (le_max_left _ _) hN)
  have hpath := cmp.gap_path hp hn hcard hm had hs (by linarith only [h₁]) hN'
  have hmesh := tail.mesh hq B r s
  rw [hcard] at hmesh
  apply risk_transfer (risk_and op (risk_and hpath hmesh))
  rintro ω ⟨ha,hmatrix,hforms⟩
  have hi := deleted_path hs had hp.1 hgap hn hpos.le hcard hm ha h₂ hmatrix hforms
  have hend := (hmatrix 1 ⟨zero_le_one,le_rfl⟩).full
  rw [show tilt r 1 = r from funext fun i => one_mul (r i)] at hend
  exact ⟨ha,hend,htrace hn hcard had hgap hm' ha hsmall hmatrix hi⟩

end RegularCapacity.Spectral
end
