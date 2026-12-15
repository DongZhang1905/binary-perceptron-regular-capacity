import RegularCapacity.Obstruction.Events
import RegularCapacity.Obstruction.Separation

/-!
# Independent auxiliary randomness by integration of sections
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Obstruction

open Matrix MeasureTheory Filter Topology
open Spectral

universe u v

theorem section_bound {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {E : Set (Ξ × Ω)} (hE : MeasurableSet E) {p : ℝ} (hp : 0 ≤ p)
    (h : ∀ x, μ.real (Prod.mk x ⁻¹' E) ≤ p) : (ν.prod μ).real E ≤ p := by
  apply ENNReal.toReal_le_of_le_ofReal hp
  rw [Measure.prod_apply hE]
  calc
    _ ≤ ∫⁻ _ : Ξ, ENNReal.ofReal p ∂ν := lintegral_mono fun x =>
      (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hp).2 (h x)
    _ = _ := by simp

/-- The seed may include the independent Gaussian coordinates.
All frozen maps use the same deterministic bound. -/
structure Trial where
  e : Experiment.{u}
  Ξ : Type v
  [meas : MeasurableSpace Ξ]
  ν : Measure Ξ
  [prob : IsProbabilityMeasure ν]
  G : Ξ → Matrix (Fin e.rows) (Fin e.cols) ℝ → Fin e.cols → ℝ
  lip : ∀ x, LipschitzOutput e.n e.L (G x)
  design : ∀ i j, Measurable (fun ω => e.D ω i j)
  output : ∀ j, Measurable (fun y : Ξ × e.Ω => G y.1 (e.D y.2) j)

attribute [instance] Trial.meas Trial.prob

namespace Trial

variable (T : Trial.{u,v})

def frozen (x : T.Ξ) := { T.e with F := T.G x, lip := T.lip x }

def price (y : T.Ξ × T.e.Ω) := (T.frozen y.1).rawCost y.2

def chance (η d : ℝ) := (T.ν.prod T.e.μ).real
  {y | near T.e.m T.e.n η d (T.e.D y.2) (T.G y.1 (T.e.D y.2))}

theorem seeded {C : Experiment.{u} → Prop} {a b c : ℝ} {N : ℕ} (h : Separated C a b c N)
    (hC : ∀ x, C (T.frozen x)) (hn : N ≤ T.e.n) (ha : |T.e.aspect-a| ≤ b) :
    (T.ν.prod T.e.μ).real {y | T.price y ≤ 2*b} ≤
      2*Real.exp (-(c*T.e.n/(1+T.e.L^2))) := by
  refine section_bound ?_ (by positivity) (fun x => h (T.frozen x) (hC x) hn ha)
  exact measurable_cost_le (D := fun y : T.Ξ × T.e.Ω => T.e.D y.2)
    (F := fun y => T.G y.1 (T.e.D y.2)) (fun i j => (T.design i j).comp measurable_snd)
    T.output T.e.m T.e.n (2*b)

theorem near_chance {b η d : ℝ} (hη : η ≤ b) (hd : d ≤ b) :
    T.chance η d ≤ (T.ν.prod T.e.μ).real {y | T.price y ≤ 2*b} := by
  refine measureReal_mono ?_
  rintro y ⟨s,hx,hy⟩
  exact cost_of_near T.e.n_pos s
    (hx.trans (mul_le_mul_of_nonneg_right hη (Real.sqrt_nonneg _))) (hy.trans hd)

end Trial

end RegularCapacity.Obstruction
end
