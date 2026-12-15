import RegularCapacity.Retiming.Normalized

/-!
# Bounding the mean speed of every path between the given endpoint laws
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Retiming

open MeasureTheory Filter Topology Set
open Columns Projection
variable {a b l r x y θ : ℝ} {v w : ℝ → ℝ} {P Q : Columns.Path}

def length (Q : Columns.Path) (w : ℝ → ℝ) := ∫ x in Ioc (0:ℝ) 1, amplitude Q w x

theorem amplitude_meas (Q : Columns.Path) (hw : Density w a b) : Measurable (amplitude Q w) :=
  hw.measurable.sqrt.mul Q.measurable_h

theorem length_eq {c : ℝ}
    (he : ∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) 1), amplitude Q w x = c) : length Q w = c := by
  unfold length
  rw [integral_congr_ae (show amplitude Q w =ᵐ[volume.restrict (Ioc (0:ℝ) 1)] fun _ => c from he),
    setIntegral_const,Real.volume_real_Ioc]
  norm_num

theorem aligned_cross (hc : Connects P Q w a b) (hv : UnitSpeed v a b) (hm : Matches P v a b) :
    (∫ x in Ioc a b, cross P (run Q hv) (product a b v w) x) = mass P a b * length Q w := by
  have hi : IntegrableOn (amplitude Q w) (Ioc (0:ℝ) 1) :=
    (amp_mem Q hc.toDensity).integrable (by norm_num)
  have he : (∫ x in Ioc a b, v x * amplitude Q w (cum a b v x)) = length Q w :=
    hv.transform.total_eq hi
  rw [← he,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hm] with x hx
  simp only [cross,hx,product_amp]
  have h := Real.sq_sqrt (hv.nonneg x)
  linear_combination mass P a b * amplitude Q w (cum a b v x) * h

theorem maximal (hs : Stationary P a b) (hab : a < b) (hc : Connects P Q w a b)
    (hl : mass P a b ≤ length Q w) :
    ∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) 1), amplitude Q w x = mass P a b := by
  obtain ⟨v,hv,hm⟩ := match_exists P hab
  have hh : spent P a b ≤ ∫ x in Ioc a b, cross P (run Q hv) (product a b v w) x := by
    rw [aligned_cross hc hv hm,← mass_sq,sq]
    exact mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg _)
  have he := (hs _ _ (aligned hc hv)).2 hh
  apply hv.equal (amplitude_meas Q hc.toDensity)
  filter_upwards [he,hm] with x hx hx'
  rw [product_amp] at hx
  exact hx.symm.trans (hx'.trans (mul_comm _ _))

theorem length_le (hs : Stationary P a b) (hab : a < b) (hc : Connects P Q w a b) :
    length Q w ≤ mass P a b := by
  rcases le_total (length Q w) (mass P a b) with h|h
  · exact h
  exact (length_eq (maximal hs hab hc h)).le

theorem extremal (hs : Stationary P a b) (hab : a < b) (hc : Connects P Q w a b)
    {g : ℝ} (hg : g ≤ length Q w) (hl : mass P a b ≤ g) :
    g = mass P a b ∧ ∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) 1), amplitude Q w x = g := by
  have he := le_antisymm (hg.trans (length_le hs hab hc)) hl
  exact ⟨he,by rw [he]; exact maximal hs hab hc (hl.trans hg)⟩

end RegularCapacity.Retiming
end
