import RegularCapacity.Remaining.Test
import Mathlib.Probability.IdentDistrib

/-!
# A universal load bound

Only symmetry in law and unit second moment of the reference
endpoint are used in this argument.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Remaining

open MeasureTheory Filter Topology Set
open Projection Columns
open ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
variable {F : Information Ω} {Z : Lp ℝ 2 μ} {a : ℝ}

structure Standard (Z : Lp ℝ 2 μ) : Prop where
  symmetric : IdentDistrib (⇑Z) (fun ω => -Z ω) μ μ
  unit : ‖Z‖^2 = 1

omit [IsFiniteMeasure μ] in
theorem negative_half (h : Standard Z) :
    (∫ ω, (max 0 (-Z ω))^2 ∂μ) = 1/2 := by
  have hi (f : ℝ → ℝ) (hc : Continuous f) (hb : ∀ x, (f x)^2 ≤ x^2) :
      Integrable (fun ω => (f (Z ω))^2) μ := by
    apply (Lp.memLp Z).integrable_sq.mono'
      ((hc.measurable.comp_aemeasurable (Lp.memLp Z).aemeasurable).pow_const 2).aestronglyMeasurable
    exact Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact hb _
  have hp := hi (fun x => max 0 x) (by fun_prop)
    (fun x => by rcases le_total x 0 with hx|hx <;>
      simp [hx,sq_nonneg])
  have hn := hi (fun x => max 0 (-x)) (by fun_prop)
    (fun x => by rcases le_total (-x) 0 with hx|hx <;>
      simp [hx,sq_nonneg])
  have he := (h.symmetric.comp (show Measurable (fun x : ℝ => (max 0 x)^2)
    from by fun_prop)).integral_eq
  have ht : (∫ ω, (max 0 (Z ω))^2 ∂μ)+(∫ ω, (max 0 (-Z ω))^2 ∂μ) = 1 := by
    rw [← integral_add hp hn,← h.unit,norm_sq]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro ω
    dsimp only
    rcases le_total (Z ω) 0 with hx|hx
    · rw [max_eq_left hx,max_eq_right (neg_nonneg.mpr hx),neg_sq]; ring
    · rw [max_eq_right hx,max_eq_left (neg_nonpos.mpr hx)]; ring
  change (∫ ω, (max 0 (Z ω))^2 ∂μ) = (∫ ω, (max 0 (-Z ω))^2 ∂μ) at he
  linarith

omit [IsFiniteMeasure μ] in
theorem correction_lower (h : Standard Z) {D : Lp ℝ 2 μ}
    (hd : ∀ᵐ ω ∂μ, 0 ≤ Z ω + D ω) : 1/2 ≤ ‖D‖^2 := by
  rw [← negative_half h,norm_sq]
  have hm : Integrable (fun ω => (max 0 (-Z ω))^2) μ :=
    by
      by_contra hn
      have he := negative_half h
      rw [integral_undef hn] at he
      norm_num at he
  apply integral_mono_ae hm (Lp.memLp D).integrable_sq
  filter_upwards [hd] with ω hw
  rcases le_total (-Z ω) 0 with hs|hs
  · rw [max_eq_left hs]; simpa using sq_nonneg (D ω)
  · rw [max_eq_right hs]
    exact pow_le_pow_left₀ hs (by linarith) 2

theorem load_bound (h : Standard Z) (ha : 0 < a) (H : TestR F Z a) : a ≤ 2 := by
  obtain ⟨P,_,hh⟩ := H
  obtain ⟨D,hz,hD⟩ := accept_iff.mp hh
  have h₁ := (mul_le_mul_of_nonneg_left (correction_lower h hz) ha.le).trans
    (hD.1.trans (capacity_bound P ⟨le_rfl,zero_le_one⟩))
  linarith

theorem bounded (F : Information Ω) (h : Standard Z) : BddAbove (loads F Z) :=
  ⟨2,fun _ ha => load_bound h ha.1 ha.2⟩

theorem above (h : Standard Z) (ha : 0 < a) (hb : threshold F Z < a) :
    ¬ TestR F Z a :=
  fun H => hb.not_ge (le_csSup (bounded F h) (show a ∈ loads F Z from ⟨ha,H⟩))
end RegularCapacity.Remaining
end
