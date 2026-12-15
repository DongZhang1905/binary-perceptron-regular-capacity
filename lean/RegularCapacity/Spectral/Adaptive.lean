import RegularCapacity.Spectral.Transfer
import RegularCapacity.Spectral.Separation
import RegularCapacity.Spectral.Net
import RegularCapacity.Spectral.FixedRisk

/-!
# A common event for all weights

The fixed-pair bound is used for each deterministic center separately.
One net controls the number of small eigenvalues. A second net is
chosen for the desired trace accuracy. Only the latter net depends on
that accuracy. The full matrix norm is imposed once after both unions.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Spectral

open Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable [DecidableEq ι] [DecidableEq κ]

open MeasureTheory Filter

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {A : Ω → Matrix ι κ ℝ} {n η M ε δ R : ℝ}

def Typical (μ : Measure Ω) (A : Ω → Matrix ι κ ℝ) (n η M ε : ℝ) :=
  ∀ (B : κ → ℝ) (r : ι → ℝ), Admissible n η B r →
    risk μ (fun ω => FixedGood (A ω) n η M ε B r) ≤ 1/2

def nearRadius (η M δ : ℝ) := (3*netRadius (entropyRate η δ M))^2

def Covered (A : Matrix ι κ ℝ) (n η M ε δ : ℝ) :=
  ∀ (B : κ → ℝ) (r : ι → ℝ), Admissible n η B r →
    Reference A n η M (pathGap η) ε δ (nearRadius η M δ) B r

theorem Typical.cover (ht : Typical μ A n η M ε)
    (hc : Concentration μ A n) (hp : η ∈ Set.Ioc (0 : ℝ) (1/2))
    (hn : 1 ≤ n) (hcard : (Fintype.card κ : ℝ) = n)
    (hm : (Fintype.card ι : ℝ)/n ≤ M) (hd : 0 < δ) :
    risk μ (fun ω => Covered (A ω) n η M ε δ) ≤ 2*Real.exp (-4*n) := by
  have hn' := zero_lt_one.trans_le hn
  have hm' : 0 ≤ M := (by positivity : 0 ≤ (Fintype.card ι : ℝ)/n).trans hm
  obtain ⟨s,hs⟩ := weight_net (ι := ι) (κ := κ) n hp hd
  let C := entropyRate η δ M
  have hC : 0 ≤ C := by unfold C entropyRate; positivity
  let P := fun (p : (κ → ℝ) × (ι → ℝ)) (ω : Ω) =>
    ∃ Y, FixedGood Y n η M ε p.1 p.2 ∧ frobSq (A ω-Y) ≤ nearRadius η M δ
  have he : ∀ p ∈ s, risk μ (P p) ≤ concentrationTail n (netRadius C) := by
    intro p h
    exact hc.near (P := fun Y => FixedGood Y n η M ε p.1 p.2)
      (ht p.1 p.2 (hs.centers p h)) (netRadius_pos hC) (concentrationTail_small hC hn)
  have hr := (risk_finset s he).trans (net_tail_bound hC (hs.card_bound hn' hcard hm))
  apply risk_transfer hr
  intro ω h B r had
  obtain ⟨p,hp',hb,hr'⟩ := hs.cover B r had
  obtain ⟨Y,hy,hdist⟩ := h p hp'
  have hg := pathGap_pos hp.1
  let s' := whitenSpectrum Y n p.1 p.2
  exact ⟨p.1,p.2,Y,hs.centers p hp',hb,hr',hy.norm,hdist,hy.gap,s',
    hy.estimates _ ⟨half_pos hg,half_le_self hg.le⟩ s'⟩


/-- The cutoff and the integer k precede the trace tolerance. Only
the lower bound on n is allowed to depend on the trace tolerance.
The last term on the right is the single common norm event. -/
theorem uniform_with_norm (M : ℝ) (hp : η ∈ Set.Ioc (0 : ℝ) (1/2)) :
    ∃ k : ℕ, ∀ ε > 0, ∀ᶠ n : ℝ in atTop,
    ∀ {ι κ Ω : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
      [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {A : Ω → Matrix ι κ ℝ},
      (Fintype.card κ : ℝ) = n → (Fintype.card ι : ℝ)/n ≤ M →
      Concentration μ A n → Typical μ A n η M (ε/3) →
      risk μ (fun ω => Bound (A ω) M ∧ UniformTraces (A ω) n η (pathGap η/2) ε k) ≤
        4*Real.exp (-4*n) + risk μ (fun ω => Bound (A ω) M) := by
  have hg := pathGap_pos hp.1
  obtain ⟨δ₀,hd₀,hmesh,_,_⟩ := transfer_mesh η M hg zero_lt_one
  obtain ⟨k,hk⟩ := eigenvalue_budget η M (nearRadius η M δ₀) hg
  refine ⟨k,?_⟩
  intro ε he
  obtain ⟨δ,hd,_,hb,htr⟩ := transfer_mesh η M hg he
  filter_upwards [eventually_ge_atTop (1 : ℝ),htr (nearRadius η M δ)] with n hn hsmall
  intro ι κ Ω _ _ _ _ _ μ _ A hcard hm hcon ht
  have hn' := zero_lt_one.trans_le hn
  have hc := ht.cover hcon hp hn hcard hm hd₀
  have hf := ht.cover hcon hp hn hcard hm hd
  have hr := risk_and hc hf
  rw [show 2*Real.exp (-4*n)+2*Real.exp (-4*n) = 4*Real.exp (-4*n) by ring] at hr
  apply risk_transfer (risk_and hr (le_refl _))
  rintro ω ⟨⟨h₁,h₂⟩,ha⟩
  refine ⟨ha,?_⟩
  intro B r had
  let s := whitenSpectrum (A ω) n B r
  have hu := (h₁ B r had).count hp.1 hg hn' hd₀.le hm had ha hmesh s
  have hv := (h₂ B r had).traces hp.1 hg hn' hd.le he hcard hm had ha hb hsmall s
  exact ⟨s,hk _ hu,hv.1,hv.2⟩

end RegularCapacity.Spectral
end
