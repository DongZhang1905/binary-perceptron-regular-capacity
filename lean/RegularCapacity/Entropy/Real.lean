import RegularCapacity.Entropy.Singular

/-!
# The real-valued form of the entropy bound
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Entropy

open MeasureTheory Filter Topology Set
open Columns Projection
variable {a r t x : ℝ} {P : Columns.Path}

theorem finite_weighted (hp : Full P) (hr : r ∈ Icc (0:ℝ) 1) :
    (∫⁻ t in Ioc r 1, weighted P t) < ⊤ :=
  lt_of_le_of_lt (weighted_bound hp hr) ENNReal.ofReal_lt_top

theorem weighted_real (P : Columns.Path) (ht : t ≤ 1) :
    (weighted P t).toReal = P.h t^2/(1-t) := by
  rw [weighted,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_ofReal (sq_nonneg _),
      ENNReal.toReal_ofReal (sub_nonneg.2 ht),div_eq_mul_inv]

theorem integrable (hp : Full P) (hr : r ∈ Icc (0:ℝ) 1) :
    IntegrableOn (fun t => P.h t^2/(1-t)) (Ioc r 1) := by
  have hi := integrable_toReal_of_lintegral_ne_top (weighted_measurable P).aemeasurable
    (finite_weighted hp hr).ne
  exact hi.congr (ae_restrict_mem measurableSet_Ioc |>.mono fun _ ht => weighted_real P ht.2)

theorem cost_le (hp : Full P) (hr : r ∈ Icc (0:ℝ) 1) :
    (∫ t in Ioc r 1, P.h t^2/(1-t)) ≤ (P.state r).eval (shape 1) := by
  have he := integral_toReal (weighted_measurable P).aemeasurable
    (ae_lt_top (weighted_measurable P) (finite_weighted hp hr).ne)
  have hh := ENNReal.toReal_le_of_le_ofReal (shape_nonneg (P.state r))
    ((weighted_le hp hr).trans_eq (mass_integral hp hr))
  refine le_trans ?_ hh
  rw [← he]
  apply le_of_eq
  exact integral_congr_ae (ae_restrict_mem measurableSet_Ioc |>.mono fun _ ht =>
    (weighted_real P ht.2).symm)

theorem real_inner (M : Law) (h : mass M < ⊤) :
    (∫ x, (1-x^2)⁻¹ ∂M.μ) = (mass M).toReal := by
  have hm : Measurable (fun x : ℝ => (ENNReal.ofReal (1-x^2))⁻¹) :=
    (show Continuous (fun x : ℝ => 1-x^2) from
      continuous_const.sub (continuous_id.pow 2)).measurable.ennreal_ofReal.inv
  apply Eq.trans _ (integral_toReal hm.aemeasurable (ae_lt_top (μ := M.μ) hm h.ne))
  apply integral_congr_ae
  filter_upwards [M.sq_bound] with x hx
  rw [ENNReal.toReal_inv,ENNReal.toReal_ofReal (sub_nonneg.2 hx)]

theorem rate_identity (hp : Full P) (hr : r ∈ Icc (0:ℝ) 1) :
    (∫ t in Ioc r 1, ∫ x, (1-x^2)⁻¹ ∂(P.rate t).μ) = (P.state r).eval (shape 1) := by
  have he := integral_toReal (mass_measurable P).aemeasurable (mass_finite hp hr)
  rw [mass_integral hp hr,ENNReal.toReal_ofReal (shape_nonneg _)] at he
  exact (integral_congr_ae ((mass_finite hp hr).mono fun t ht => real_inner (P.rate t) ht)).trans he

theorem shape_tail (hp : Full P) (hr : r ∈ Icc (0:ℝ) 1) :
    (∫ t in Ioc r 1, P.h t^2/(1-t)) ≤ ∫ t in Ioc r 1, ∫ x, (1-x^2)⁻¹ ∂(P.rate t).μ := by
  rw [rate_identity hp hr]
  exact cost_le hp hr

end RegularCapacity.Entropy
end
