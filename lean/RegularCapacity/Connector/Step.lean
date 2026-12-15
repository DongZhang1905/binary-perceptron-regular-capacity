import RegularCapacity.Connector.Rate

/-!
# Conversion of the martingale identity into a weak variance step
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Connector

open MeasureTheory Filter Topology Set
open Columns Flow
open scoped Real
variable {x y r t s : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {H Y : Ω → ℝ} {M N : Law} {p : ℝ → ℝ}

theorem Bounded.int (hh : Bounded μ H) : Integrable H μ :=
  (integrable_const 1).mono' hh.measurable.aestronglyMeasurable hh.bound

theorem Bounded.test (hh : Bounded μ H) (hp : Continuous p) :
    Integrable (fun ω => p (H ω)) μ := by
  obtain ⟨C,_,hc⟩ := within hp
  exact (integrable_const C).mono' (hp.measurable.comp hh.measurable).aestronglyMeasurable
    (hh.bound.mono fun ω ho => hc _ ho)

omit [IsProbabilityMeasure μ] in
theorem Bounded.product (hh : Bounded μ H) (hp : Continuous p) {Z : Ω → ℝ}
    (hz : Integrable Z μ) : Integrable (fun ω => p (H ω)*Z ω) μ := by
  obtain ⟨C,_,hc⟩ := within hp
  exact hz.bdd_mul (hp.measurable.comp hh.measurable).aestronglyMeasurable
    (hh.bound.mono fun ω ho => hc _ ho)

structure Couple (μ : Measure Ω) (H Y : Ω → ℝ) (M N : Law) : Prop where
  first : Bounded μ H
  last : Bounded μ Y
  left : ∀ p, Continuous p → (∫ ω, p (H ω) ∂μ) = M.eval p
  right : ∀ p, Continuous p → (∫ ω, p (Y ω) ∂μ) = N.eval p
  martingale : ∀ p, Continuous p → (∫ ω, p (H ω)*(Y ω-H ω) ∂μ) = 0

def Step (M N : Law) := ∃ a ≥ 0, ∃ R : Law, ∀ T : Test,
  N.eval T.f - M.eval T.f = 1/2*(a*R.eval T.dd)

theorem Couple.step (h : Couple μ H Y M N) : Step M N := by
  obtain ⟨hx,hy⟩ := measurable h.first h.last
  obtain ⟨ha,hb⟩ := point_cost h.first h.last
  have hn : ∀ᵐ z ∂μ.prod unif, 0 ≤ cost H Y z := hb.mono fun _ he => he.1
  obtain ⟨R,hr⟩ := weight_exists hx ha hy (cost_int h.first h.last) hn
  refine ⟨_, integral_nonneg_of_ae hn,R,fun T => ?_⟩
  have hi : Integrable (fun ω => T.d (H ω)*(Y ω-H ω)) μ :=
    h.first.product (continuous_d T) (h.last.int.sub h.first.int)
  rw [hr _ T.continuous,integrated h.first h.last]
  unfold remainder
  rw [integral_sub (f := fun ω => T.f (Y ω)-T.f (H ω)) ((h.last.test T.cont).sub (h.first.test T.cont)) hi,
    integral_sub (h.last.test T.cont) (h.first.test T.cont),
    h.right _ T.cont,h.left _ T.cont,h.martingale _ (continuous_d T)]
  ring

end RegularCapacity.Connector
end
