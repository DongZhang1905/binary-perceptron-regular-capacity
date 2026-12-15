import RegularCapacity.Gaussian.Scaling
import RegularCapacity.Spectral.Distribution

/-!
# The row, column and comparison-vector tails from entrywise Gaussian hypotheses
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
variable {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ}
variable {g : Ξ → ι → ℝ} {h : Ξ → κ → ℝ} {M : ℝ} {z : ℝ → ℝ}

structure Entries (μ : Measure Ω) (A : Ω → Matrix ι κ ℝ) (n : ℝ) : Prop where
  ind : IndependentEntries μ A
  law : ∀ i j, HasLaw (fun ω => √n*A ω i j) normal μ

omit [Fintype ι] [Fintype κ] in
theorem Entries.standard (ha : Entries μ A n) :
    Standard μ (fun p : ι × κ => fun ω => √n*A ω p.1 p.2) :=
  ⟨fun p => ha.law p.1 p.2,ha.ind.indep.comp (fun _ x => √n*x) (fun _ => measurable_const.mul measurable_id)⟩

theorem Entries.tails [IsProbabilityMeasure μ] (ha : Entries μ A n) (hn : 0 < n) (hr : 0 < R)
    (hi : (Fintype.card ι:ℝ) ≤ R*n) (hj : (Fintype.card κ:ℝ) ≤ R*n)
    (hk : 0 ≤ K) (he : 0 < ε) : EntryTails μ A n K ε (rate R K ε n) := by
  refine ⟨ha.ind,fun i => quad hn hr hj ?_ hk he,fun j => quad hn hr hi ?_ hk he⟩
  · exact ha.standard.precomp (e := fun j => (i,j)) (fun _ _ h => congrArg Prod.snd h)
  exact ha.standard.precomp (e := fun i => (i,j)) (fun _ _ h => congrArg Prod.fst h)

theorem rates (hr : 0 < R) (hz : Tendsto z atTop (𝓝 0)) : TailRates (rate R) z :=
  ⟨fun _ _ _ _ _ _ => rate_nonneg _ _ _ _,fun _ hk _ he => rate_small hr hk he,hz⟩

variable [DecidableEq κ]

def MinMax (μ : Measure Ω) (A : Ω → Matrix ι κ ℝ)
    (ν : Measure Ξ) (g : Ξ → ι → ℝ) (h : Ξ → κ → ℝ) (n : ℝ) :=
  ∀ η ∈ Ioc (0:ℝ) (1/2), ∀ B r, Admissible n η B r → ∀ t ∈ Icc (0:ℝ) 1,
    GordonComparison μ A ν g h n (trialBudget η) t (gordonGap η/2) B r

theorem spectral_of_comparison [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ha : Entries μ A n) (hn : 0 < n) (hr : 0 < R)
    (hi : (Fintype.card ι:ℝ) ≤ R*n) (hj : (Fintype.card κ:ℝ) ≤ R*n)
    (hg : Standard ν (fun i ω => √n*g ω i)) (hh : Standard ν (fun j ω => √n*h ω j))
    (hc : MinMax μ A ν g h n) (hl : Concentration μ A n)
    (hm : risk μ (fun ω => Bound (A ω) M) ≤ z n) :
    SpectralInputs μ A ν g h n M (rate R) z := by
  refine ⟨hm,hl,fun η hη => ?_,fun _ hk _ he => ha.tails hn hr hi hj hk he⟩
  have hk : 0 ≤ momentBudget η := by unfold momentBudget; positivity
  exact ⟨hc η hη,quad hn hr hi hg hk (gordonTol_pos hη.1),
    quad hn hr hj hh hk (gordonTol_pos hη.1)⟩

end RegularCapacity.Gaussian
end
