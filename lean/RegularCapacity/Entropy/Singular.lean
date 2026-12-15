import RegularCapacity.Entropy.Limit
import RegularCapacity.Entropy.Jensen

/-!
# The weighted inequality and absence of endpoint mass in the rate
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Entropy

open MeasureTheory Filter Topology Set
open Columns Projection
variable {a r t x : ℝ} {P : Columns.Path}

def weighted (P : Columns.Path) (t : ℝ) :=
  ENNReal.ofReal (P.h t^2) * (ENNReal.ofReal (1-t))⁻¹

theorem comparison (hp : Full P) (ht : t ∈ Icc (0:ℝ) 1) :
    weighted P t ≤ mass (P.rate t) := by
  rw [weighted,← lag_limit,mass,law_limit,ENNReal.mul_iSup]
  apply iSup_mono
  intro n
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (cost_control hp (rad_gt n) ht)

theorem weighted_measurable (P : Columns.Path) : Measurable (weighted P) :=
  P.sq_measurable.ennreal_ofReal.mul
    (measurable_const.sub measurable_id).ennreal_ofReal.inv

theorem weighted_le (hp : Full P) (hr : r ∈ Icc (0:ℝ) 1) :
    (∫⁻ t in Ioc r 1, weighted P t) ≤ ∫⁻ s in Ioc r 1, mass (P.rate s) := by
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact comparison hp ⟨hr.1.trans ht.1.le,ht.2⟩

theorem weighted_bound (hp : Full P) (hr : r ∈ Icc (0:ℝ) 1) :
    (∫⁻ t in Ioc r 1, weighted P t) ≤ ENNReal.ofReal (bound r) :=
  (weighted_le hp hr).trans ((mass_integral hp hr).trans_le
    (ENNReal.ofReal_le_ofReal (mean_bound hp hr)))

theorem mass_finite (hp : Full P) (hr : r ∈ Icc (0:ℝ) 1) :
    ∀ᵐ s ∂volume.restrict (Ioc r 1), mass (P.rate s) < ⊤ :=
  ae_lt_top (mass_measurable P) (by rw [mass_integral hp hr]; exact ENNReal.ofReal_ne_top)

theorem interior_law (M : Law) (ht : mass M < ⊤) :
    ∀ᵐ x ∂M.μ, x^2 < 1 := by
  have hm : Measurable (fun x : ℝ => (ENNReal.ofReal (1-x^2))⁻¹) :=
    (show Continuous (fun x : ℝ => 1-x^2) from continuous_const.sub (continuous_id.pow 2)).measurable.ennreal_ofReal.inv
  filter_upwards [ae_lt_top (μ := M.μ) hm ht.ne] with x hx
  by_contra! hh
  change (ENNReal.ofReal (1-x^2))⁻¹ < ⊤ at hx
  rw [ENNReal.ofReal_of_nonpos (sub_nonpos.2 hh),ENNReal.inv_zero] at hx
  exact lt_irrefl _ hx

theorem interior_rate (hp : Full P) :
    ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) 1), ∀ᵐ x ∂(P.rate s).μ, x^2 < 1 :=
  (mass_finite hp (r := 0) ⟨le_rfl,zero_le_one⟩).mono fun t ht => interior_law (P.rate t) ht

theorem shape_nonneg (M : Law) : 0 ≤ M.eval (shape 1) := by
  apply integral_nonneg_of_ae
  filter_upwards [M.support] with x hx
  apply mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
  apply Real.binEntropy_nonneg <;> unfold state <;> norm_num <;> linarith [hx.1,hx.2]

end RegularCapacity.Entropy
end
