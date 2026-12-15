import RegularCapacity.Spectral.Adaptive

/-!
# Distributional inputs and the simultaneous trace estimate

The comparison and concentration inequalities are hypotheses. A
quadratic-form rate o(1/n) at each fixed tolerance is sufficient.
Only convergence to zero is required of the norm tail. The rates
are chosen before the dimension and the data.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Spectral

open Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable [DecidableEq ι] [DecidableEq κ]

open MeasureTheory Filter Topology

/-- q K ε n bounds one deterministic quadratic-form failure.
z n bounds the common operator norm failure. -/
structure TailRates (q : ℝ → ℝ → ℝ → ℝ) (z : ℝ → ℝ) : Prop where
  nonneg : ∀ K ≥ 0, ∀ ε > 0, ∀ n > 0, 0 ≤ q K ε n
  quad : ∀ K ≥ 0, ∀ ε > 0, Tendsto (fun n => n*q K ε n) atTop (𝓝 0)
  norm : Tendsto z atTop (𝓝 0)

variable {q : ℝ → ℝ → ℝ → ℝ} {z : ℝ → ℝ} {η ε n M : ℝ}

structure SpectralInputs {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) (A : Ω → Matrix ι κ ℝ) (ν : Measure Ξ) (g : Ξ → ι → ℝ)
    (h : Ξ → κ → ℝ) (n M : ℝ) (q : ℝ → ℝ → ℝ → ℝ) (z : ℝ → ℝ) : Prop where
  norm : risk μ (fun ω => Bound (A ω) M) ≤ z n
  concentration : Concentration μ A n
  comparison : ∀ η ∈ Set.Ioc (0 : ℝ) (1/2),
    ComparisonInputs μ A ν g h n η (q (momentBudget η) (gordonTol η) n)
  quadratic : ∀ K ≥ 0, ∀ ε > 0, EntryTails μ A n K ε (q K ε n)

theorem TailRates.eventually_small (h : TailRates q z) (M : ℝ)
    (s : Finset ℝ) {K J ε δ : ℝ} (hk : 0 ≤ K) (hj : 0 ≤ J) (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ n : ℝ in atTop, ∀ m : ℝ, m/n ≤ M →
      fixedRisk m n s (q K ε n) (q J δ n) (z n) ≤ 1/2 := by
  have hp := h.quad K hk ε he
  have hq := h.quad J hj δ hd
  have hl : Tendsto (fun n => z n + (s.card*(1+M)*8*(n*q K ε n) +
      s.card*(1+M)*(n*q J δ n))) atTop (𝓝 0) := by
    simpa using h.norm.add ((hp.const_mul (s.card*(1+M)*8)).add
      (hq.const_mul (s.card*(1+M))))
  filter_upwards [eventually_ge_atTop (1:ℝ),hl.eventually_lt_const (by norm_num : (0:ℝ)<1/2)]
    with n hn hlow
  intro m hm
  have hn' := zero_lt_one.trans_le hn
  rw [div_le_iff₀ hn'] at hm
  have hm₁ : 1+m ≤ (1+M)*n := by linarith
  have hm₂ : m+n ≤ (1+M)*n := by linarith
  have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm₁
    (h.nonneg K hk ε he n hn')) (by positivity : 0 ≤ (s.card:ℝ))
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm₂
    (h.nonneg J hj δ hd n hn')) (by positivity : 0 ≤ (s.card:ℝ))
  unfold fixedRisk
  linarith only [h₁,h₂,hlow]


theorem typical_eventually (hr : TailRates q z) (M : ℝ)
    (hp : η ∈ Set.Ioc (0 : ℝ) (1/2)) (he : 0 < ε) :
    ∀ᶠ n : ℝ in atTop,
    ∀ {ι κ Ω Ξ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
      [MeasurableSpace Ω] [MeasurableSpace Ξ] {μ : Measure Ω} {ν : Measure Ξ}
      [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      {A : Ω → Matrix ι κ ℝ} {g : Ξ → ι → ℝ} {h : Ξ → κ → ℝ},
      (Fintype.card κ : ℝ) = n → (Fintype.card ι : ℝ)/n ≤ M →
      SpectralInputs μ A ν g h n M q z → Typical μ A n η M ε := by
  obtain ⟨δ,hd,s,N,hf⟩ := fixed_risk M hp he
  have hl := hr.eventually_small M s
    (by unfold momentBudget; positivity : 0 ≤ momentBudget η)
    (fixedBudget_nonneg η (pathGap η) M) (gordonTol_pos hp.1) hd
  filter_upwards [eventually_gt_atTop (0 : ℝ),eventually_ge_atTop N,hl] with n hn hN hsmall
  intro ι κ Ω Ξ _ _ _ _ _ _ μ ν _ _ A g h hcard hm inp B r had
  have hk := fixedBudget_nonneg η (pathGap η) M
  exact (hf hn hN hcard hm had (hr.nonneg _ hk δ hd n hn)
    (inp.comparison η hp) (inp.quadratic _ hk δ hd) inp.norm).trans (hsmall _ hm)

/-- One cutoff and one integer work at all fixed trace tolerances.
The weights are universally quantified inside the probability event. -/
theorem simultaneous_traces (hr : TailRates q z) (M : ℝ)
    (hp : η ∈ Set.Ioc (0 : ℝ) (1/2)) :
    ∃ k : ℕ, ∀ ε > 0, ∀ᶠ n : ℝ in atTop,
    ∀ {ι κ Ω Ξ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
      [MeasurableSpace Ω] [MeasurableSpace Ξ] {μ : Measure Ω} {ν : Measure Ξ}
      [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      {A : Ω → Matrix ι κ ℝ} {g : Ξ → ι → ℝ} {h : Ξ → κ → ℝ},
      (Fintype.card κ : ℝ) = n → (Fintype.card ι : ℝ)/n ≤ M →
      SpectralInputs μ A ν g h n M q z →
      risk μ (fun ω => Bound (A ω) M ∧
        UniformTraces (A ω) n η (pathGap η/2) ε k) ≤ 4*Real.exp (-4*n) + z n := by
  obtain ⟨k,hk⟩ := uniform_with_norm M hp
  refine ⟨k,?_⟩
  intro ε he
  filter_upwards [hk ε he,typical_eventually hr M hp (by positivity : 0 < ε/3)]
    with n hu ht
  intro ι κ Ω Ξ _ _ _ _ _ _ μ ν _ _ A g h hcard hm inp
  exact (hu hcard hm inp.concentration (ht hcard hm inp)).trans
    (add_le_add_right inp.norm _)

end RegularCapacity.Spectral
end
