import RegularCapacity.Gaussian.Metric

/-!
# Converting standard Gaussian concentration to the scaled matrix outer-risk convention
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

def EuclideanTail := ∀ (d : ℕ) (f : E d → ℝ) (L : NNReal), 0 < d → 0 < L →
  LipschitzWith L f → ∀ r : ℝ, 0 < r →
    (euclidean d).real {x | r ≤ |f x - ∫ y, f y ∂euclidean d|} ≤
      2*Real.exp (-r^2/(2*(L:ℝ)^2))

theorem transfer [IsProbabilityMeasure μ] (ht : EuclideanTail)
    (ha : Entries μ A n) (hn : 0 < n) (e : ι × κ ≃ Fin d) :
    Concentration μ A n := by
  intro f hf
  let g := f ∘ matrixOf e n
  let c := ∫ x, g x ∂euclidean d
  have he (ω) : g (flatten e n (A ω)) = f (A ω) := by
    exact congrArg f (recover e hn (A ω))
  rcases Nat.eq_zero_or_pos d with hd|hd
  · subst d
    refine ⟨g 0,fun r hr => ?_⟩
    have hh (ω) : f (A ω) = g 0 :=
      (he ω).symm.trans (congrArg g (Subsingleton.elim _ _))
    simp [risk,hh,hr.le,concentrationTail]
    positivity
  refine ⟨c,fun r hr => ?_⟩
  let L := ((√n)⁻¹).toNNReal
  have hl : 0 < L := Real.toNNReal_pos.mpr (by positivity)
  have hg : LipschitzWith L g := lipschitz e hn hf
  have ht' := ht d g L hd hl hg r hr
  have hconst : -r^2/(2*(L:ℝ)^2) = -(n*r^2/2) := by
    rw [show (L:ℝ) = (√n)⁻¹ from Real.coe_toNNReal _ (by positivity),inv_pow,Real.sq_sqrt hn.le]
    field_simp
  rw [hconst] at ht'
  have hs : MeasurableSet {x | r ≤ |g x-c|} :=
    measurableSet_le measurable_const (hg.continuous.sub continuous_const).abs.measurable
  have hw := flatten_law ha e
  refine le_trans ?_ ht'
  change μ.real {ω | ¬ |f (A ω)-c| ≤ r} ≤ (euclidean d).real {x | r ≤ |g x-c|}
  rw [Measure.real,Measure.real,← hw.map_eq,Measure.map_apply_of_aemeasurable hw.aemeasurable hs]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
  intro ω hω
  change r ≤ |g (flatten e n (A ω))-c|
  rw [he ω]
  exact (lt_of_not_ge hω).le

end RegularCapacity.Gaussian
end
