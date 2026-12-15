import RegularCapacity.Entropy.Comparison

/-!
# The monotone singular limit, including boundary atoms
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Entropy

open MeasureTheory Filter Topology Set
open Columns Projection
variable {a r t x : ℝ} {P : Columns.Path}

def rad (n : ℕ) : ℝ := 1+1/((n:ℝ)+1)

theorem rad_gt (n : ℕ) : 1 < rad n := lt_add_of_pos_right _ (by positivity)

theorem rad_lim : Tendsto rad atTop (𝓝 1) := by
  unfold rad
  simpa only [add_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1

theorem rad_anti : Antitone rad := by
  intro m n h
  apply add_le_add le_rfl
  exact div_le_div_of_nonneg_left zero_le_one (by positivity)
    (add_le_add (Nat.cast_le.mpr h) le_rfl)

theorem lag_mono (t : ℝ) : Monotone (fun n => lag (rad n) t) := by
  intro m n h
  apply inv_anti₀ (sub_pos.mpr ((min_le_right _ _).trans_lt (span (rad_gt n))))
  exact sub_le_sub (pow_le_pow_left₀ (zero_le_one.trans (rad_gt n).le) (rad_anti h) 2) le_rfl

theorem weight_mono (x : ℝ) : Monotone (fun n => weight (rad n) x) := lag_mono (x^2)

theorem lag_limit (t : ℝ) :
    (⨆ n, ENNReal.ofReal (lag (rad n) t)) = (ENNReal.ofReal (1-t))⁻¹ := by
  have hm : Monotone (fun n => ENNReal.ofReal (lag (rad n) t)) :=
    fun _ _ h => ENNReal.ofReal_le_ofReal (lag_mono t h)
  apply tendsto_nhds_unique (tendsto_atTop_iSup hm)
  have he (n) : ENNReal.ofReal (lag (rad n) t) =
      (ENNReal.ofReal (rad n^2-min t 1))⁻¹ :=
    ENNReal.ofReal_inv_of_pos (sub_pos.mpr ((min_le_right t _).trans_lt (span (rad_gt n))))
  have hh : ENNReal.ofReal (1-min t 1) = ENNReal.ofReal (1-t) := by
    rcases le_total t 1 with h|h
    · rw [min_eq_left h]
    · rw [min_eq_right h,sub_self,ENNReal.ofReal_zero,ENNReal.ofReal_of_nonpos (sub_nonpos.2 h)]
  simp only [he]
  rw [← hh]
  simpa only [one_pow] using (ENNReal.tendsto_ofReal ((rad_lim.pow 2).sub_const (min t 1))).inv

theorem law_limit (M : Law) :
    (∫⁻ x, (ENNReal.ofReal (1-x^2))⁻¹ ∂M.μ) =
      ⨆ n, ENNReal.ofReal (M.eval (weight (rad n))) := by
  have he (x) : (ENNReal.ofReal (1-x^2))⁻¹ =
      ⨆ n, ENNReal.ofReal (weight (rad n) x) := (lag_limit (x^2)).symm
  simp only [he]
  rw [lintegral_iSup (fun n => (cont_weight (rad_gt n)).measurable.ennreal_ofReal)
    (fun _ _ h x => ENNReal.ofReal_le_ofReal (weight_mono x h))]
  exact iSup_congr fun n => (ofReal_integral_eq_lintegral_ofReal
    (M.integrable (cont_weight (rad_gt n))) (.of_forall fun x => (weight_pos (rad_gt n) x).le)).symm

end RegularCapacity.Entropy
end
