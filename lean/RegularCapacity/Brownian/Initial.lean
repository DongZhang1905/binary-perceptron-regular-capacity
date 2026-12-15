import RegularCapacity.Brownian.Zero
import RegularCapacity.Entropy.Tail

/-!
# Positive mean and nonzero row energy for every feasible positive load
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Brownian

open MeasureTheory Filter Topology Set
open Columns ProbabilityTheory Projection RegularCapacity.Positive
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}
variable {B : NNReal → Ω → ℝ}
variable [IsProbabilityMeasure μ] {P : Columns.Path} {a : ℝ} {D : Lp ℝ 2 μ}
variable (H : IsPreBrownianReal B μ)

omit [IsProbabilityMeasure μ] in
theorem endpoint_mean : (∫ ω, endpoint H ω ∂μ) = 0 :=
  (integral_congr_ae (endpoint_ae H)).trans (H.integral_eval 1)

theorem nonconstant (hd : ∀ᵐ ω ∂μ, 0 ≤ endpoint H ω + D ω) :
    0 < ‖((natural H).past μ).residual 0 D‖^2 := by
  have he : ((natural H).past μ).residual 0 D ≠ 0 := by
    intro hz
    have hx : D = ((natural H).past μ).predict 0 D := sub_eq_zero.1 hz
    have hc : ⇑D =ᵐ[μ] fun _ => ∫ ω, D ω ∂μ :=
      (EventuallyEq.of_eq (congrArg (fun d : Lp ℝ 2 μ => ⇑d) hx)).trans
        (((natural H).prediction 0 D).trans (initial_cond H D))
    apply no_shift H (∫ ω, D ω ∂μ)
    filter_upwards [hd,hc] with ω h h'
    rwa [← h']
  exact sq_pos_of_pos (norm_pos_iff.2 he)

theorem mean_positive (hp : Full P) (ha : 0 < a)
    (hd : ∀ᵐ ω ∂μ, 0 ≤ endpoint H ω+D ω)
    (hc : Within ((natural H).past μ) a (capacityAt P.h 0) (capacityAt P.h) D) :
    0 < ∫ ω, D ω ∂μ := by
  let Y := endpoint H + D
  have hn : 0 ≤ᵐ[μ] ⇑Y := by
    filter_upwards [hd,Lp.coeFn_add (endpoint H) D] with ω h he
    rwa [show Y = _ from rfl,he,Pi.add_apply]
  have he : (∫ ω, Y ω ∂μ) = ∫ ω, D ω ∂μ := by
    rw [integral_congr_ae (Lp.coeFn_add (endpoint H) D),
      integral_add' ((Lp.memLp (endpoint H)).integrable (by norm_num))
        ((Lp.memLp D).integrable (by norm_num)),endpoint_mean,zero_add]
  rw [← he]
  apply lt_of_le_of_ne (integral_nonneg_of_ae hn)
  intro hz
  have hy := (integral_eq_zero_iff_of_nonneg_ae hn
    ((Lp.memLp Y).integrable (by norm_num))).1 hz.symm
  have hD : D = -endpoint H := by
    have hh : endpoint H + D = 0 := Lp.ext (hy.trans (Lp.coeFn_zero _ _ _).symm)
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hh)
  have hi : ∀ᶠ r in 𝓝[<] (1:ℝ), r ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  obtain ⟨r,hr,h⟩ := (hi.and (Entropy.uniform ha)).exists
  have hu := hc.2 r (Ioo_subset_Icc_self hr)
  have hq : ((natural H).past μ).residual r D =
      -((natural H).past μ).residual r (endpoint H) := by
    rw [hD]
    simp only [Past.residual,Past.predict,map_neg]
    abel
  rw [hq,norm_neg,residual_terminal H (Ioo_subset_Icc_self hr),mul_comm] at hu
  exact not_lt_of_ge hu (h P hp)

theorem initial_slack (hp : Full P) (ha : 0 < a)
    (hd : ∀ᵐ ω ∂μ, 0 ≤ endpoint H ω+D ω)
    (hc : Within ((natural H).past μ) a (capacityAt P.h 0) (capacityAt P.h) D) :
    a*‖((natural H).past μ).residual 0 D‖^2 < capacityAt P.h 0 := by
  rw [initial_residual]
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_left
    (sub_lt_self _ (sq_pos_of_pos (mean_positive H hp ha hd hc))) ha) hc.1

end RegularCapacity.Brownian
end
