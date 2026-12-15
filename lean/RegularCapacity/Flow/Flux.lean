import RegularCapacity.Flow.Observables

/-!
# A common integrable bound for the derivative over all initial states
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Flow

open MeasureTheory Filter Topology Set
open ProbabilityTheory Heat Columns
open Smoothing (normal)
open scoped Real
variable {t s x y g d : ℝ}
variable {M : Law} {p : ℝ → ℝ}

theorem scaled_bound (F : Signal) (hd : 0 < d) (ht : t ∈ Icc (0:ℝ) (1-d))
    {C : ℝ} (hc : 0 ≤ C) (hb : ∀ x, ‖x‖ ≤ 1 → ‖p x‖ ≤ C) (z : ℝ × ℝ) :
    ‖p (current F t z) * scale F t z^2‖ ≤ C*(2/d)^2 := by
  rw [norm_mul,norm_pow]
  have he := ht.2.trans_lt (sub_lt_self 1 hd)
  exact mul_le_mul (hb _ (F.unit he z)) (pow_le_pow_left₀ (norm_nonneg _) (F.dx hd ht z) 2)
    (sq_nonneg _) hc

theorem scaled_int (M : Law) (F : Signal) (hp : Continuous p) (ht : t ∈ Ico (0:ℝ) 1) :
    Integrable (fun z => p (current F t z) * scale F t z^2) (base M) := by
  obtain ⟨C,hc,hb⟩ := within hp
  exact integ ((hp.measurable.comp (state_meas F t)).mul ((scale_meas F t).pow_const 2))
    (scaled_bound F (sub_pos.mpr ht.2) ⟨ht.1,by linarith⟩ hc hb)

theorem flux_eq (M : Law) (F : Signal) (hp : Continuous p) (ht : t ∈ Ico (0:ℝ) 1) :
    flux M F p t = ∫ x, generator (F.row x) p t ∂M.μ :=
  integral_prod _ (scaled_int M F hp ht)

theorem flux_int (M : Law) (F : Signal) (hp : Continuous p) (ht : t < 1) :
    IntegrableOn (flux M F p) (Ioc 0 t) := by
  obtain ⟨C,hc,hb⟩ := within hp
  refine (integrable_const (C*(2/(1-t))^2)).mono' (flux_meas M F hp).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := t))] with s hs
  exact bounded_integral (scaled_bound F (sub_pos.mpr ht)
    (show s ∈ Icc (0:ℝ) (1-(1-t)) from ⟨hs.1.le,by linarith [hs.2]⟩) hc hb)

theorem average_bound (F : Signal) {C : ℝ} (hb : ∀ x, ‖x‖ ≤ 1 → ‖p x‖ ≤ C)
    (ht : t < 1) (x : ℝ) : ‖average (F.row x) p t‖ ≤ C :=
  bounded_integral fun g => hb _ ((F.payoff x).state ht g)

theorem uniform (F : Signal) (hd : 0 < d) (ht : t ∈ Icc (0:ℝ) (1-d))
    {C : ℝ} (hc : 0 ≤ C) (hb : ∀ x, ‖x‖ ≤ 1 → ‖p x‖ ≤ C) (x : ℝ) :
    ‖generator (F.row x) p t / 2‖ ≤ C*(2/d)^2/2 := by
  rw [norm_div,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact div_le_div_of_nonneg_right
    (bounded_integral (μ := normal) fun g => scaled_bound F hd ht hc hb (x,g)) (by norm_num)

end RegularCapacity.Flow
end
