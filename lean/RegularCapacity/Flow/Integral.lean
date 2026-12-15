import RegularCapacity.Flow.Flux

/-!
# The weak heat evolution under the initial law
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

theorem derivative (M : Law) (F : Signal) (ht : t ∈ Ioo (0:ℝ) 1) (T : Test) :
    HasDerivAt (eval M F T.f) (flux M F T.dd t/2) t := by
  let d := (1-t)/2
  have hd : 0 < d := half_pos (sub_pos.mpr ht.2)
  have hs : Ioo (0:ℝ) (1-d) ∈ 𝓝 t := Ioo_mem_nhds ht.1 (by unfold d; linarith [ht.2])
  obtain ⟨C,hc,hb⟩ := within T.continuous
  obtain ⟨K,_,hk⟩ := within T.cont
  have hi : Integrable (fun x => average (F.row x) T.f t) M.μ :=
    integ (average_meas F T.cont t) (average_bound F hk ht.2)
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s x => average (F.row x) T.f s)
    (F' := fun s x => generator (F.row x) T.dd s/2)
    hs (Eventually.of_forall fun s => (average_meas F T.cont s).aestronglyMeasurable)
    hi ((generator_meas F T.continuous t).div_const 2).aestronglyMeasurable
    (Eventually.of_forall fun x s h => uniform F hd (Ioo_subset_Icc_self h) hc hb x)
    (integrable_const (C*(2/d)^2/2))
    (Eventually.of_forall fun x s h => (F.payoff x).equation
      ⟨h.1,h.2.trans (sub_lt_self 1 hd)⟩ T)).2
  rw [flux_eq M F T.continuous ⟨ht.1.le,ht.2⟩,← integral_div]
  exact h.congr_of_eventuallyEq ((gt_mem_nhds ht.2).mono fun _ h => eval_eq M F T.cont h)

theorem evolution (M : Law) (F : Signal) (ht : t ∈ Ico (0:ℝ) 1) (T : Test) :
    eval M F T.f t - eval M F T.f 0 =
      1/2 * ∫ s in Ioc (0:ℝ) t, flux M F T.dd s := by
  have hi : IntervalIntegrable (fun s => flux M F T.dd s/2) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
      ((flux_int M F T.continuous ht.2).div_const 2)
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (f := eval M F T.f)
    (fun s h => (eval_cont M F T.cont (h.2.trans_lt ht.2)).continuousWithinAt)
    (fun s h => derivative M F ⟨h.1,h.2.trans ht.2⟩ T) hi,
    intervalIntegral.integral_of_le ht.1, integral_div]
  ring

end RegularCapacity.Flow
end
