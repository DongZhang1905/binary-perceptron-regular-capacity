import RegularCapacity.Spectral.PathRisk
import RegularCapacity.Spectral.Diagonal

/-!
# Simultaneous events along a sequence of dimensions

One measurable set at each dimension works for all fixed accuracy
levels, all bounded data and, in the path case, all times bounded
away from zero. No independence between the choices and the matrix
is needed.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Spectral

open MeasureTheory Filter Topology
universe u v w o b

theorem UniformJoint.relax {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {A : Matrix ι κ ℝ} {n L K τ δ ε : ℝ}
    (h : UniformJoint.{u,v,w} A n K τ δ) (hl : L ≤ K) (he : δ ≤ ε) :
    UniformJoint.{u,v,w} A n L τ ε := by
  intro E _ _ e x v p ρ hb hr
  have hb' : PathBounds n p K ρ e x v :=
    {hb with trace := hb.trace.trans hl, fixed := hb.fixed.trans hl, ratio := hb.ratio.trans hl}
  exact (h hb' hr).trans_le he

theorem choose_accuracy {ε : ℝ} (he : 0 < ε) (L : ℝ) :
    ∃ k : ℕ, L ≤ k ∧ accuracy k ≤ ε := by
  exact (((tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop L)).and
    (accuracy_zero.eventually_le_const he)).exists

variable {I : ℕ → Type u} {J : ℕ → Type v} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
variable [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (J i)]
variable {Ω : ℕ → Type o} {Ξ : ℕ → Type b}
variable [∀ i, MeasurableSpace (Ω i)] [∀ i, MeasurableSpace (Ξ i)]
variable {μ : ∀ i, Measure (Ω i)} {ν : ∀ i, Measure (Ξ i)}
variable [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
variable {g : ∀ i, Ξ i → I i → ℝ} {h : ∀ i, Ξ i → J i → ℝ}
variable {q : ℝ → ℝ → ℝ → ℝ} {z : ℝ → ℝ} {n : ℕ → ℝ} {M : ℝ}

theorem joint_events
    {A : ∀ i, Ω i → Matrix (I i) (J i) ℝ}
    (hr : TailRates q z) (hn : Tendsto n atTop atTop)
    (hc : ∀ᶠ i in atTop, (Fintype.card (J i) : ℝ) = n i)
    (hm : ∀ᶠ i in atTop, (Fintype.card (I i) : ℝ)/n i ≤ M)
    (hi : ∀ᶠ i in atTop, SpectralInputs (μ i) (A i) (ν i) (g i) (h i) (n i) M q z) :
    ∃ G, HighProbability μ G ∧ ∀ L : ℝ, ∀ ε > 0, ∃ τ > 0,
      ∀ᶠ i in atTop, ∀ ω ∈ G i, UniformJoint.{u,v,w} (A i ω) (n i) L τ ε := by
  choose τ hp hb using fun k : ℕ => joint_risk.{u,v,o,b,w} hr M k (accuracy_pos k)
  let P := fun (k : ℕ) i (ω : Ω i) => UniformJoint.{u,v,w} (A i ω) (n i) k (τ k) (accuracy k)
  have hf (k) : Tendsto (fun i => risk (μ i) (P k i)) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => risk_nonneg) _
      ((joint_failure_vanishes hr).comp hn)
    filter_upwards [hn.eventually (hb k),hc,hm,hi] with i he hcard hratio hin
    exact he hcard hratio hin
  obtain ⟨G,hG,hu⟩ := diagonal_events hf
  refine ⟨G,hG,?_⟩
  intro L ε he
  obtain ⟨k,hk,hε⟩ := choose_accuracy he L
  refine ⟨τ k,hp k,?_⟩
  filter_upwards [hu k] with i hj
  intro ω hω
  exact UniformJoint.relax (hj ω hω) hk hε

theorem brownian_joint_events
    {Y : ∀ i, ℝ → Ω i → Matrix (I i) (J i) ℝ}
    (hr : TailRates q z) (hn : Tendsto n atTop atTop)
    (hc : ∀ᶠ i in atTop, (Fintype.card (J i) : ℝ) = n i)
    (hm : ∀ᶠ i in atTop, (Fintype.card (I i) : ℝ)/n i ≤ M)
    (hy : ∀ᶠ i in atTop, BrownianInputs (μ i) (Y i))
    (hi : ∀ᶠ i in atTop, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      SpectralInputs (μ i) (normalized (Y i) t) (ν i) (g i) (h i) (n i) M q z) :
    ∃ G, HighProbability μ G ∧ ∀ a > 0, ∀ L : ℝ, ∀ ε > 0, ∃ τ > 0,
      ∀ᶠ i in atTop, ∀ ω ∈ G i, ∀ t ∈ Set.Icc a 1,
        UniformJoint.{u,v,w} (normalized (Y i) t ω) (n i) L τ ε := by
  have ha (k : ℕ) : accuracy k ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨accuracy_pos k, (div_le_one (by positivity : 0 < (k:ℝ)+1)).mpr (by simp)⟩
  choose τ hp C _ hb using fun k : ℕ =>
    brownian_joint_risk.{w,u,v,o,b} hr M k (ha k) (accuracy_pos k)
  let P := fun (k : ℕ) i (ω : Ω i) => ∀ t ∈ Set.Icc (accuracy k) 1,
    UniformJoint.{u,v,w} (normalized (Y i) t ω) (n i) k (τ k) (accuracy k)
  have hf (k) : Tendsto (fun i => risk (μ i) (P k i)) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => risk_nonneg) _
      ((path_failure_vanishes hr (C k)).comp hn)
    filter_upwards [hn.eventually (hb k),hc,hm,hy,hi] with i he hcard hratio hpath hin
    exact he hcard hratio hpath hin
  obtain ⟨G,hG,hu⟩ := diagonal_events hf
  refine ⟨G,hG,?_⟩
  intro a ha' L ε he
  obtain ⟨k,hk,hε⟩ := choose_accuracy (lt_min ha' he) L
  obtain ⟨ha'',he'⟩ := le_min_iff.mp hε
  refine ⟨τ k,hp k,?_⟩
  filter_upwards [hu k] with i hj
  intro ω hω t ht
  exact UniformJoint.relax (hj ω hω t ⟨ha''.trans ht.1,ht.2⟩) hk he'

end RegularCapacity.Spectral
end
