import RegularCapacity.Flow.Motion

/-!
# Uniform bounds for the observables at a fixed positive smoothing variance
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Flow

open MeasureTheory Filter Topology Set
open ProbabilityTheory Heat Columns
open Smoothing (normal)
open scoped Real
variable {t s x y g d : ℝ} {f : ℝ → ℝ}

theorem within {p : ℝ → ℝ} (hc : Continuous p) :
    ∃ K ≥ 0, ∀ x, ‖x‖ ≤ 1 → ‖p x‖ ≤ K := by
  obtain ⟨K,hK⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  exact ⟨K,(norm_nonneg _).trans (hK 0 (by constructor <;> norm_num)),fun x hx =>
    hK x (abs_le.mp hx)⟩

theorem continuous_d (T : Test) : Continuous T.d :=
  continuous_iff_continuousAt.mpr fun x => (T.second x).continuousAt

theorem Payoff.fixed (h : Payoff f) (ht : t ∈ Ico (0:ℝ) 1) :
    Continuous (position f t) ∧ Continuous (diffusion f t) ∧ Continuous (curvature f t) ∧
    ∀ g, ‖diffusion f t g‖ ≤ 2/(1-t) ∧ ‖curvature f t g‖ ≤ 2/(1-t) := by
  refine ⟨continuous_iff_continuousAt.mpr fun g => (h.space ht.2 g).continuousAt,
    continuous_iff_continuousAt.mpr fun g => (h.space₂ ht.2 g).continuousAt,?_,
    fun g => ⟨h.dx (sub_pos.mpr ht.2) le_rfl (sub_le_self _ ht.1) _,
      h.dxx (sub_pos.mpr ht.2) le_rfl _⟩⟩
  refine continuous_iff_continuousAt.mpr fun g => ?_
  exact (smooth (g := g) heat2 h ht.2).comp (f := fun y => (t,y))
    (x := g) (continuous_const.prodMk continuous_id).continuousAt

theorem Payoff.test_bound (h : Payoff f) (ht : t ∈ Ico (0:ℝ) 1)
    {p : ℝ → ℝ} (hc : Continuous p) :
    ∃ K ≥ 0, ∀ g, ‖p (position f t g)‖ ≤ K := by
  obtain ⟨K,hk,hb⟩ := within hc
  exact ⟨K,hk,fun g => hb _ (h.state ht.2 g)⟩

theorem Payoff.weighted (h : Payoff f) (ht : t ∈ Ico (0:ℝ) 1)
    {p : ℝ → ℝ} (hc : Continuous p) :
    Integrable (fun g => p (position f t g)*diffusion f t g^2) normal := by
  obtain ⟨K,hk,hb⟩ := h.test_bound ht hc
  obtain ⟨hc₀,hc₁,_,hb'⟩ := h.fixed ht
  refine integ (((hc.comp hc₀).mul (hc₁.pow 2)).measurable) (C := K*(2/(1-t))^2) ?_
  intro g
  simp only [norm_mul,norm_pow]
  exact mul_le_mul (hb g) (pow_le_pow_left₀ (norm_nonneg _) (hb' g).1 2) (sq_nonneg _) hk

end RegularCapacity.Flow
end
