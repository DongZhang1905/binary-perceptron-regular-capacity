import RegularCapacity.Spectral.Brownian

/-!
# Simultaneous joint estimate over positive Brownian times

Fix a compact interval [a,1] with a > 0. Choose a deterministic mesh
before the dimension and observations. The joint loss, rather than a
spectral subspace, is then compared between adjacent times.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Spectral

open Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable [DecidableEq ι] [DecidableEq κ]

open MeasureTheory Filter Topology
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {Y : ℝ → Ω → Matrix ι κ ℝ} {a M L d ε τ n z : ℝ}

def segment (Y : ℝ → Ω → Matrix ι κ ℝ) (t d M : ℝ) (ω : Ω) :=
  ∀ u ∈ Set.Icc t (min (t+d) 1), Bound (Y u ω-Y t ω) (d*M)

omit [DecidableEq ι] [DecidableEq κ] in
theorem BrownianInputs.segment_risk (h : BrownianInputs μ Y)
    (hm : 0 ≤ M) (hd : 0 ≤ d) (hop : risk μ (fun ω => Bound (normalized Y 1 ω) M) ≤ z)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    risk μ (segment Y t d M) ≤ 2*z := by
  have hab : t ≤ min (t+d) 1 := le_min (le_add_of_nonneg_right hd) ht.2
  have hs : min (t+d) 1 - t ≤ d := by linarith [min_le_left (t+d) (1:ℝ)]
  exact (h.maximal ht.1 hab (min_le_right _ _) hm hs).trans
    (mul_le_mul_of_nonneg_left hop (by norm_num))

theorem path_cover {s : Finset ℝ} (hs : TimeMesh s d) (ha : a ∈ Set.Ioc (0 : ℝ) 1)
    {t : ℝ} (ht : t ∈ Set.Icc a 1) :
    ∃ u ∈ s, t ∈ Set.Icc (max a u) (min (max a u + d) 1) := by
  obtain ⟨u,hu,hle,hd⟩ := hs.cover t ⟨ha.1.le.trans ht.1,ht.2⟩
  exact ⟨u,hu,max_le ht.1 hle,le_min (by linarith [le_max_right a u]) ht.2⟩

theorem path_risk_finset.{w} (h : BrownianInputs μ Y) (ha : a ∈ Set.Ioc (0 : ℝ) 1)
    (hm : 0 ≤ M) (hd : 0 ≤ d) {r : ℝ} (hr : 0 < r)
    (hstep : 4*d*M/a ≤ r^2) (he : changeCost L*r ≤ ε/2)
    {s : Finset ℝ} (hs : TimeMesh s d)
    (hop : ∀ t ∈ Set.Ioc (0 : ℝ) 1, risk μ (fun ω => Bound (normalized Y t ω) M) ≤ z)
    (hj : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      risk μ (fun ω => UniformJoint.{_,_,w} (normalized Y t ω) n L τ (ε/2)) ≤
        4*Real.exp (-4*n)+z) :
    risk μ (fun ω => ∀ t ∈ Set.Icc a 1,
      UniformJoint.{_,_,w} (normalized Y t ω) n L τ ε) ≤
      s.card*(4*Real.exp (-4*n)+4*z) := by
  let P := fun t ω => Bound (normalized Y t ω) M ∧ segment Y t d M ω ∧
    UniformJoint.{_,_,w} (normalized Y t ω) n L τ (ε/2)
  have hb : ∀ u ∈ s, risk μ (P (max a u)) ≤ 4*Real.exp (-4*n)+4*z := by
    intro u hu
    have ht : max a u ∈ Set.Ioc (0 : ℝ) 1 :=
      ⟨ha.1.trans_le (le_max_left _ _),max_le ha.2 (hs.inside u hu).2⟩
    have hv := h.segment_risk hm hd (hop 1 ⟨zero_lt_one,le_rfl⟩)
      (max a u) ⟨ht.1.le,ht.2⟩
    exact (risk_and (hop _ ht) (risk_and hv (hj _ ht))).trans (by linarith)
  apply risk_transfer (risk_finset s (P := fun u => P (max a u)) hb)
  intro ω hω t ht
  obtain ⟨u,hu,ht'⟩ := path_cover hs ha ht
  obtain ⟨hn,hi,hj'⟩ := hω u hu
  have hδ : t-max a u ≤ d := by linarith [ht'.2.trans (min_le_left _ _)]
  have he' := normalized_diff ha.1 (le_max_left _ u) ht'.1 hδ hm hn (hi _ ht')
  have he'' : ε/2+changeCost L*r ≤ ε := by linarith
  apply UniformJoint.move (A' := normalized Y (max a u) ω) (d := r) (ε := ε/2)
  · exact hj'
  · exact hr.le
  · exact he'.mono hstep
  · exact he''


variable {q : ℝ → ℝ → ℝ → ℝ} {z₀ : ℝ → ℝ}

theorem path_failure_vanishes (hr : TailRates q z₀) (C : ℝ) :
    Tendsto (fun n : ℝ => C*(4*Real.exp (-4*n)+4*z₀ n)) atTop (𝓝 0) := by
  have ht := (tendsto_id (x := (atTop : Filter ℝ))).const_mul_atTop_of_neg
    (by norm_num : (-4:ℝ) < 0)
  simpa only [Function.comp_def,id_eq,mul_zero,zero_add] using
    (((Real.tendsto_exp_atBot.comp ht).const_mul 4).add (hr.norm.const_mul 4)).const_mul C

/-- The same event controls every observation time and every admissible
choice of the Hilbert-valued data. The constant C is the mesh size. -/
theorem brownian_joint_risk.{w} (hr : TailRates q z₀) (M L : ℝ)
    (ha : a ∈ Set.Ioc (0 : ℝ) 1) (he : 0 < ε) :
    ∃ τ > 0, ∃ C ≥ 0, ∀ᶠ n : ℝ in atTop,
    ∀ {ι κ Ω Ξ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
      [MeasurableSpace Ω] [MeasurableSpace Ξ] {μ : Measure Ω} {ν : Measure Ξ}
      [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      {Y : ℝ → Ω → Matrix ι κ ℝ} {g : Ξ → ι → ℝ} {h : Ξ → κ → ℝ},
      (Fintype.card κ : ℝ) = n → (Fintype.card ι : ℝ)/n ≤ M →
      BrownianInputs μ Y →
      (∀ t ∈ Set.Ioc (0 : ℝ) 1, SpectralInputs μ (normalized Y t) ν g h n M q z₀) →
      risk μ (fun ω => ∀ t ∈ Set.Icc a 1,
        UniformJoint.{_,_,w} (normalized Y t ω) n L τ ε) ≤
        C*(4*Real.exp (-4*n)+4*z₀ n) := by
  obtain ⟨τ,hτ,hj⟩ := joint_risk.{_,_,_,_,w} hr M L (half_pos he)
  obtain ⟨r,hpos,hl,_⟩ := small_mesh (changeCost L) 0 (half_pos he) zero_lt_one
  obtain ⟨d,hd,hs,_⟩ := small_mesh (4*M/a) 0 (sq_pos_of_pos hpos) zero_lt_one
  have hstep : 4*d*M/a ≤ r^2 := by rwa [show 4*d*M/a = 4*M/a*d by ring]
  obtain ⟨s,hmesh⟩ := time_mesh hd
  refine ⟨τ,hτ,s.card,by positivity,?_⟩
  filter_upwards [hj,eventually_gt_atTop (0:ℝ)] with n hfixed hn
  intro ι κ Ω Ξ _ _ _ _ _ _ μ ν _ _ Y g h hcard hm hpath hin
  have hm' : 0 ≤ M := (by positivity : 0 ≤ (Fintype.card ι : ℝ)/n).trans hm
  apply path_risk_finset hpath ha hm' hd.le hpos hstep hl hmesh
  · exact fun t ht => (hin t ht).norm
  · exact fun t ht => hfixed hcard hm (hin t ht)

end RegularCapacity.Spectral
end
