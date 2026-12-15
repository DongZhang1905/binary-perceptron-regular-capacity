import RegularCapacity.Entropy.Real
import RegularCapacity.Variance.Interior

/-!
# Uniform smallness of the remaining budget and the interior switch criterion
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Entropy

open MeasureTheory Filter Topology Set
open Columns Projection
variable {a r t x : ℝ} {P : Columns.Path}

theorem inner_integrable (M : Law) (h : mass M < ⊤) :
    Integrable (fun x => (1-x^2)⁻¹) M.μ := by
  have hm : Measurable (fun x : ℝ => (ENNReal.ofReal (1-x^2))⁻¹) :=
    (show Continuous (fun x : ℝ => 1-x^2) from
      continuous_const.sub (continuous_id.pow 2)).measurable.ennreal_ofReal.inv
  have hi := integrable_toReal_of_lintegral_ne_top (μ := M.μ) hm.aemeasurable h.ne
  apply hi.congr
  filter_upwards [M.sq_bound] with x hx
  rw [ENNReal.toReal_inv,ENNReal.toReal_ofReal (sub_nonneg.2 hx)]

theorem rate_integrable (hp : Full P) (hr : r ∈ Icc (0:ℝ) 1) :
    IntegrableOn (fun t => ∫ x, (1-x^2)⁻¹ ∂(P.rate t).μ) (Ioc r 1) := by
  have hn := (mass_integral hp hr).trans_ne ENNReal.ofReal_ne_top
  have hi := integrable_toReal_of_lintegral_ne_top (mass_measurable P).aemeasurable hn
  exact hi.congr ((mass_finite hp hr).mono fun t ht => (real_inner (P.rate t) ht).symm)

theorem tail (hp : Full P) (hr : r ∈ Icc (0:ℝ) 1) :
    capacityAt P.h r ≤ (1-r)*bound r := by
  have hi := (cost_le hp hr).trans (mean_bound hp hr)
  apply le_trans _ (mul_le_mul_of_nonneg_left hi (sub_nonneg.2 hr.2))
  rw [← integral_const_mul]
  apply integral_mono_ae (P.integrable_sq r 1) ((integrable hp hr).const_mul (1-r))
  have hm : ∀ᵐ t ∂volume.restrict (Ioc r 1), t ∈ Ioo r 1 := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hm] with t ht
  have hn := sub_pos.mpr ht.2
  change P.h t ^ 2 ≤ (1-r)*(P.h t^2/(1-t))
  rw [← mul_div_assoc,le_div_iff₀ hn]
  nlinarith [mul_nonneg (sub_nonneg.mpr ht.1.le) (sq_nonneg (P.h t))]

theorem uniform {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ r : ℝ in 𝓝[<] 1, ∀ P : Columns.Path, Full P → capacityAt P.h r < (1-r)*ε := by
  have hb := bound_continuous.tendsto 1
  rw [bound_end] at hb
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0:ℝ) < 1),
    (hb.eventually (gt_mem_nhds he)).filter_mono nhdsWithin_le_nhds] with r hr hh
  intro P hp
  exact (tail hp (Ioo_subset_Icc_self hr)).trans_lt
    (mul_lt_mul_of_pos_left hh (sub_pos.mpr hr.2))

theorem switch (hp : Full P) {B : ℝ → ℝ} (h : Slack.Costs B (capacityAt P.h)) :
    ∃! Q, Q ∈ Ioo (0:ℝ) 1 ∧ Slack.Transition (capacityAt P.h - B) Q :=
  h.entropy_switch fun _ hr => tail hp ⟨hr.1,hr.2.le⟩

end RegularCapacity.Entropy
end
