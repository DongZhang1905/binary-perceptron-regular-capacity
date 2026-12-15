import RegularCapacity.Spectral.Distribution

/-!
# Uniform high-probability form of the joint inequality

For each positive accuracy the theorem fixes a positive threshold
for the Gram operator norm divided by n. On a single event the
inequality holds for every choice of vectors and every Hilbert frame
obeying the bounds, including choices made using the matrix.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Spectral

open Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable [DecidableEq ι] [DecidableEq κ]

open MeasureTheory Filter Topology

variable {q : ℝ → ℝ → ℝ → ℝ} {z : ℝ → ℝ} {ε n : ℝ}

def UniformJoint (A : Matrix ι κ ℝ) (n L τ ε : ℝ) : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e : ι → κ → E} {x : κ → ℝ} {v : κ → E} {p ρ : ℝ},
    PathBounds n p L ρ e x v → ρ/n ≤ τ → jointGap n p A e x v < ε

theorem joint_failure_vanishes (hr : TailRates q z) :
    Tendsto (fun n : ℝ => 4*Real.exp (-4*n)+z n) atTop (𝓝 0) := by
  have ht := (tendsto_id (x := (atTop : Filter ℝ))).const_mul_atTop_of_neg
    (by norm_num : (-4:ℝ) < 0)
  simpa only [Function.comp_def,id_eq,mul_zero,zero_add] using
    ((Real.tendsto_exp_atBot.comp ht).const_mul 4).add hr.norm

theorem joint_risk (hr : TailRates q z) (M L : ℝ) (he : 0 < ε) :
    ∃ τ > 0, ∀ᶠ n : ℝ in atTop,
    ∀ {ι κ Ω Ξ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
      [MeasurableSpace Ω] [MeasurableSpace Ξ] {μ : Measure Ω} {ν : Measure Ξ}
      [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      {A : Ω → Matrix ι κ ℝ} {g : Ξ → ι → ℝ} {h : Ξ → κ → ℝ},
      (Fintype.card κ : ℝ) = n → (Fintype.card ι : ℝ)/n ≤ M →
      SpectralInputs μ A ν g h n M q z →
      risk μ (fun ω => UniformJoint (A ω) n L τ ε) ≤ 4*Real.exp (-4*n) + z n := by
  obtain ⟨η,hp,t,ht,hsmall⟩ := choose_cutoff L he
  obtain ⟨k,hk⟩ := simultaneous_traces hr M hp
  let K := budget η (pathGap η/2) M k
  obtain ⟨τ,hτ,h₁,h₂⟩ := small_mesh K (L+L)
    (by positivity : 0 < t/3) (by positivity : 0 < t/3)
  have hu := (tendsto_id (x := (atTop : Filter ℝ))).const_div_atTop (L+K*L)
  refine ⟨τ,hτ,?_⟩
  filter_upwards [hk τ hτ,eventually_gt_atTop (0:ℝ),
    hu.eventually_lt_const (by positivity : 0 < t/3)] with n htr hn hrem
  intro ι κ Ω Ξ _ _ _ _ _ _ μ ν _ _ A g h hcard hm inp
  have hm' : 0 ≤ M := (by positivity : 0 ≤ (Fintype.card ι : ℝ)/n).trans hm
  have hc := half_pos (pathGap_pos hp.1)
  have hK : 0 ≤ K := budget_nonneg hp.1 hc hm' _
  apply risk_transfer (htr hcard hm inp)
  rintro ω ⟨ha,hu'⟩ E _ _ e x v p ρ hb ho
  have hf := hu'.regularize hn hp.1 hc ha hm
  have bound : K*(ρ/n) + (L+L)*τ + (L+K*L)/n ≤ t := by
    change (L+K*L)/n < t/3 at hrem
    linarith only [h₁,h₂,hrem,mul_le_mul_of_nonneg_left ho hK]
  have htest := hb.test hf hK hτ.le bound
  have hdc : 0 ≤ driftCost n p e v := div_nonneg (div_nonneg
    (energy_nonneg (drift e v)) (mul_nonneg hn.le hb.noiseScale)) hn.le
  exact lt_of_le_of_lt (excess_le hn hcard (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
    hdc (le_add_of_nonneg_right (mul_nonneg hb.noiseScale (energy_nonneg _))) hb.trace
    hb.ratio hp.1 hp.2 ht.le htest) hsmall

end RegularCapacity.Spectral
end
