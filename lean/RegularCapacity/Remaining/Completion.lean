import RegularCapacity.Remaining.Test
import RegularCapacity.Columns.Join

/-!
# Completing the limiting column path

The rate tests give a bound with the original, possibly asymmetric,
column measures. Join a prefix to their symmetrization. This yields
the full column path and the comparison needed by the row projection.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Remaining

open MeasureTheory Filter Topology Set
open Projection Columns
open Endpoint

structure Limit (m : Measure ℝ) (a : ℝ) where
  C : Clock m
  reveal : TimeChange m C.t
  R : ℝ → Rates
  state : ℝ → ℝ → ℝ
  zero : ∀ᵐ x ∂m, C.p x = 0 → C.Q x = 0
  raw : Columns.Path
  initial : Columns.Path
  suffix : Evolves raw 1 reveal.start 1
  first : Evolves initial 1 0 reveal.start
  centered : (initial.state 0).moment = 0
  match_at : Meets initial raw.symm reveal.start
  data : ∀ᵐ x ∂m, 0 < C.p x →
    RowLaw (R x) (C.Q x) (state x) ∧ (R x).a = a ∧
    (R x).p = C.p x ∧ (R x).P = C.P x ∧ (R x).T = reveal.T x ∧
    Represents (raw.state (C.t x)).μ (R x).col (R x).m ∧
    Represents (raw.rate (C.t x)).μ (R x).col (R x).k

namespace Limit

variable {m : Measure ℝ} {a : ℝ} (D : Limit m a)

def path : Columns.Path := Columns.join D.match_at

theorem later (x : ℝ) : D.reveal.start ≤ D.C.t x := by
  rw [D.reveal.cumulative]
  exact le_add_of_nonneg_right (integral_nonneg D.reveal.nonneg)

theorem full : Full D.path :=
  D.match_at.full ⟨D.reveal.initial,(D.later _).trans_eq D.reveal.terminal⟩
    D.first D.centered D.suffix.symm

theorem comparison (x : ℝ)
    (hm : Represents (D.raw.state (D.C.t x)).μ (D.R x).col (D.R x).m)
    (hk : Represents (D.raw.rate (D.C.t x)).μ (D.R x).col (D.R x).k) :
    affinity (D.R x).col (D.R x).m (D.R x).k ^2 ≤ D.path.h (D.C.t x)^2 := by
  rw [← independent hm hk,path,D.match_at.after (D.later x)]
  exact pow_le_pow_left₀ (overlap_nonneg _ _) (D.raw.increases _) _

def link : Link m a D.path.h where
  C := D.C
  reveal := D.reveal
  R := D.R
  state := D.state
  integrable := D.path.integrable_sq _ _
  zero := D.zero
  data := by
    filter_upwards [D.data] with x hx
    intro hp
    obtain ⟨hr,ha,hp,hP,hT,hm,hk⟩ := hx hp
    exact ⟨hr,ha,hp,hP,hT,D.comparison x hm hk⟩

end Limit
end RegularCapacity.Remaining
end
