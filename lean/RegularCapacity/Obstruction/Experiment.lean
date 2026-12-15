import RegularCapacity.Obstruction.Vanishing
import RegularCapacity.Obstruction.Terminal

/-!
# Varying dimensions and deterministic Lipschitz outputs
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Obstruction

open Matrix MeasureTheory Filter Topology
open Spectral

universe u

/-- D is the normalized design. The argument of F has been rescaled accordingly. -/
structure Experiment where
  rows : ℕ
  cols : ℕ
  rows_pos : 0 < rows
  cols_pos : 0 < cols
  Ω : Type u
  [meas : MeasurableSpace Ω]
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]
  D : Ω → Matrix (Fin rows) (Fin cols) ℝ
  F : Matrix (Fin rows) (Fin cols) ℝ → Fin cols → ℝ
  L : ℝ
  nonneg : 0 ≤ L
  lip : LipschitzOutput cols L F

attribute [instance] Experiment.meas Experiment.prob

namespace Experiment

variable (e : Experiment)

def m := (e.rows : ℝ)
def n := (e.cols : ℝ)
def aspect := e.m / e.n
def ratio := e.L / √e.n

theorem m_pos : 0 < e.m := Nat.cast_pos.2 e.rows_pos
theorem n_pos : 0 < e.n := Nat.cast_pos.2 e.cols_pos
theorem card_m : (Fintype.card (Fin e.rows) : ℝ) = e.m := by rw [Fintype.card_fin,m]
theorem card_n : (Fintype.card (Fin e.cols) : ℝ) = e.n := by rw [Fintype.card_fin,n]
theorem ratio_nonneg : 0 ≤ e.ratio := div_nonneg e.nonneg (Real.sqrt_nonneg _)

def rawCost (ω : e.Ω) := cost e.m e.n (e.D ω) (e.F (e.D ω))
def clippedCost (ω : e.Ω) := cost e.m e.n (e.D ω) (clip (e.F (e.D ω)))
def width := scale e.m e.n e.L

theorem shrink (ω : e.Ω) : |e.clippedCost ω| ≤ e.rawCost ω := by
  rw [clippedCost,abs_of_nonneg (cost_nonneg e.m_pos _ _ _)]
  exact clip_cost _ _ _ _

theorem concentrated (h : Concentration e.μ e.D e.n) :
    ∃ c, Centered e.μ e.rawCost e.width c :=
  cost_center e.m_pos e.n_pos e.card_m e.card_n e.nonneg e.lip h

end Experiment

/-- The only limit regime needed by the separation argument. -/
structure Regime (C : Experiment.{u} → Prop) (a : ℝ) (X : ℕ → Experiment.{u}) : Prop where
  mem : ∀ i, C (X i)
  grows : Tendsto (fun i => (X i).n) atTop atTop
  aspect : Tendsto (fun i => (X i).aspect) atTop (𝓝 a)
  slow : Tendsto (fun i => (X i).ratio) atTop (𝓝 0)

/-- The asymptotic obstruction required for a uniform finite-size bound. -/
def Excluded (C : Experiment.{u} → Prop) (a : ℝ) :=
  ∀ X : ℕ → Experiment.{u}, Regime C a X →
    ¬Remaining.Small (fun i => (X i).μ) (fun i => (X i).clippedCost)

end RegularCapacity.Obstruction
end
