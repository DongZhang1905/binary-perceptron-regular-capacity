import RegularCapacity.Spectral.Mesh

/-!
# A common gap along the whole time interval

The fixed-array comparison is applied only on a deterministic time
mesh, at the original row weights and at each array with one weight
set to zero. The operator norm event is not used in this step.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Spectral

open Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable [DecidableEq ι] [DecidableEq κ]

open MeasureTheory
variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
variable {μ : Measure Ω} {ν : Measure Ξ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
variable {n M η q δ : ℝ} {A : Ω → Matrix ι κ ℝ} {B : κ → ℝ} {r : ι → ℝ}
variable {g : Ξ → ι → ℝ} {h : Ξ → κ → ℝ} {s : Finset ℝ}

def pathGap (η : ℝ) := gordonGap η/4

theorem pathGap_pos (hp : 0 < η) : 0 < pathGap η := div_pos (gordonGap_pos hp) (by norm_num)

/-- The one-sided comparison and the two deterministic quadratic
tail inequalities. These are external distributional inputs. -/
structure ComparisonInputs (μ : Measure Ω) (A : Ω → Matrix ι κ ℝ)
    (ν : Measure Ξ) (g : Ξ → ι → ℝ) (h : Ξ → κ → ℝ) (n η q : ℝ) : Prop where
  compare : ∀ B r, Admissible n η B r → ∀ t ∈ Set.Icc (0 : ℝ) 1,
    GordonComparison μ A ν g h n (trialBudget η) t (gordonGap η/2) B r
  row : QuadTail ν g n (momentBudget η) (gordonTol η) q
  col : QuadTail ν h n (momentBudget η) (gordonTol η) q

theorem ComparisonInputs.gap_path (inp : ComparisonInputs μ A ν g h n η q)
    (hp : η ∈ Set.Ioc (0 : ℝ) (1/2)) (hn : 0 < n) (hc : (Fintype.card κ : ℝ) = n)
    (hm : (Fintype.card ι : ℝ)/n ≤ M) (had : Admissible n η B r)
    (hs : TimeMesh s δ) (hδ : δ*M*(1/η^2) ≤ gordonGap η/8)
    (hN : 1/n*(1/η^2) ≤ gordonGap η/8) :
    risk μ (fun ω => ∀ t ∈ Set.Icc (0 : ℝ) 1, Gaps (A ω) n (pathGap η) B (tilt r t)) ≤
      s.card * (1 + Fintype.card ι : ℝ) * (8*q) := by
  let P := fun (u : ℝ) (a : ι → ℝ) (ω : Ω) =>
    Gap (whiten (A ω) n B (tilt a u)) (gordonGap η/2)
  have hr : ∀ u ∈ s, ∀ a, Admissible n η B a → risk μ (P u a) ≤ 8*q :=
    fun u hu a ha => gap_risk hp ha hn hc (hs.inside u hu)
      (inp.compare _ _ ha _ (hs.inside u hu)) inp.row inp.col
  let Q := fun u ω => P u r ω ∧ ∀ i, P u (eraseWeight r i) ω
  have hq : ∀ u ∈ s, risk μ (Q u) ≤ 8*q + Fintype.card ι * (8*q) := by
    intro u hu
    exact risk_and (hr u hu r had) (risk_all
      (P := fun i => P u (eraseWeight r i)) fun i => hr u hu _ (had.erase hn i))
  rw [mul_assoc,add_mul,one_mul]
  apply risk_transfer (risk_finset s hq)
  intro ω hω t ht
  obtain ⟨u,hu,hle,hsmall⟩ := hs.cover t ht
  obtain ⟨h₁,h₂⟩ := hω u hu
  refine ⟨((show Gap _ _ from h₁).advance had hp.1 hn hm ht hle hsmall).mono ?_,?_⟩
  · unfold pathGap
    linarith [gordonGap_pos hp.1]
  · intro i
    have h' := Gap.advance (h₂ i) (had.erase hn i) hp.1 hn hm ht hle hsmall
    apply (h'.erase i had hp.1 hn ht).mono
    unfold pathGap
    linarith

end RegularCapacity.Spectral
end
