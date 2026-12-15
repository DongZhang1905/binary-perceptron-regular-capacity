import RegularCapacity.Columns.Support
import RegularCapacity.Projection.Link

/-!
# The remaining-variance test

The input is an observation filtration and its square-integrable
terminal variable. For the application they are the natural Brownian
filtration and its endpoint. Both the total and all prediction errors
use one correction in the same L² space.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Remaining

open MeasureTheory Filter Topology Set
open Projection Columns

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
variable {F : Information Ω} {Z : Lp ℝ 2 μ} {a b : ℝ} {P : Columns.Path}

def Accept (F : Information Ω) (Z : Lp ℝ 2 μ) (a : ℝ) (P : Columns.Path) : Prop :=
  Feasible F Z a (capacityAt P.h 0) (capacityAt P.h)

def TestR (F : Information Ω) (Z : Lp ℝ 2 μ) (a : ℝ) : Prop :=
  ∃ P : Columns.Path, Full P ∧ Accept F Z a P

def loads (F : Information Ω) (Z : Lp ℝ 2 μ) := {a : ℝ | 0 < a ∧ TestR F Z a}

def threshold (F : Information Ω) (Z : Lp ℝ 2 μ) := sSup (loads F Z)

theorem accept_iff : Accept F Z a P ↔
    ∃ D : Lp ℝ 2 μ, (∀ᵐ ω ∂μ, 0 ≤ Z ω+D ω) ∧
      Within (F.past μ) a (capacityAt P.h 0) (capacityAt P.h) D := by
  simp only [Accept,Feasible,F.within_iff]

theorem Accept.mono (H : Accept F Z a P) (hb : b ≤ a) : Accept F Z b P := by
  obtain ⟨D,hz,hD⟩ := accept_iff.mp H
  exact accept_iff.mpr ⟨D,hz,(mul_le_mul_of_nonneg_right hb (sq_nonneg _)).trans hD.1,
    fun r hr => (mul_le_mul_of_nonneg_right hb (sq_nonneg _)).trans (hD.2 r hr)⟩

theorem TestR.mono (H : TestR F Z a) (hb : b ≤ a) : TestR F Z b := by
  obtain ⟨P,hP,h⟩ := H
  exact ⟨P,hP,h.mono hb⟩

theorem below (ha : 0 < a) (hb : a < threshold F Z) : TestR F Z a := by
  have hn : (loads F Z).Nonempty := by
    by_contra h
    rw [threshold,not_nonempty_iff_eq_empty.mp h,Real.sSup_empty] at hb
    exact ha.not_ge hb.le
  obtain ⟨b,hb,he⟩ := exists_lt_of_lt_csSup hn hb
  exact hb.2.mono he.le

theorem capacity_bound (P : Columns.Path) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    capacityAt P.h r ≤ 1-r := by
  apply le_trans (integral_mono (P.integrable_sq r 1) (integrable_const (1:ℝ))
    (fun _ => overlap_sq_le))
  rw [setIntegral_const,Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr hr.2),
    smul_eq_mul,mul_one]
end RegularCapacity.Remaining
end
