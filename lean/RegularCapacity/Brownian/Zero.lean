import RegularCapacity.Brownian.Martingale

/-!
# Trivial initial information and the lower Gaussian tail
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Brownian

open MeasureTheory Filter Topology Set
open ProbabilityTheory Projection RegularCapacity.Positive
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}
variable {B : NNReal → Ω → ℝ}

variable (H : IsPreBrownianReal B μ)

theorem hist_zero : hist H 0 =ᵐ[μ] fun _ => (0 : Iic (0:NNReal) → ℝ) := by
  filter_upwards [(motion H).eval_zero_ae_eq_zero] with ω hw
  ext t
  have he : t.val = 0 := le_antisymm t.property (by positivity)
  exact (congrArg (fun s => obs H s ω) he).trans hw

variable [IsProbabilityMeasure μ]

theorem initial_indep : Indep m (info H 0) μ := by
  have h : IndepFun (id : Ω → Ω) (hist H 0) μ :=
    (indepFun_const_right id _).congr .rfl (hist_zero H).symm
  rw [info_eq]
  change Indep (MeasurableSpace.comap id m) _ μ at h
  rwa [MeasurableSpace.comap_id] at h

theorem initial_cond (D : Lp ℝ 2 μ) :
    μ[D | (natural H).sigma 0] =ᵐ[μ] fun _ => ∫ ω, D ω ∂μ :=
  by
    have hh := condExp_indep_eq (μ := μ) (le_refl m) (info_le H 0)
      (Lp.stronglyMeasurable D) (initial_indep H)
    exact hh

theorem initial_residual (D : Lp ℝ 2 μ) :
    ‖((natural H).past μ).residual 0 D‖^2 = ‖D‖^2-(∫ ω, D ω ∂μ)^2 := by
  let x := ∫ ω, D ω ∂μ
  have hi := (Lp.memLp D).integrable (by norm_num)
  have hh := (Lp.memLp D).integrable_sq
  rw [Information.residual_sq,norm_sq D]
  have he : (∫ ω, (D ω-μ[D | (natural H).sigma 0] ω)^2 ∂μ) =
      ∫ ω, (D ω^2-2*x*D ω)+x^2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [initial_cond H D] with ω hw
    change μ[D | (natural H).sigma 0] ω = x at hw
    rw [hw]
    ring
  have hu : Integrable (fun ω => D ω^2-2*x*D ω) μ := hh.sub (hi.const_mul _)
  rw [he,integral_add hu (integrable_const _),
    integral_sub hh (hi.const_mul _),integral_const_mul,integral_const,probReal_univ,one_smul]
  unfold x
  ring

omit [IsProbabilityMeasure μ] in
theorem no_shift (c : ℝ) : ¬∀ᵐ ω ∂μ, 0 ≤ endpoint H ω+c := by
  intro hh
  have hx := (H.hasLaw_eval 1).congr (endpoint_ae H)
  have ht : ∀ᵐ x ∂gaussianReal 0 1, -c ≤ x := by
    rw [← hx.ae_iff (p := fun x => -c ≤ x)
      (measurableSet_setOfPred.mp (measurableSet_le measurable_const measurable_id))]
    exact hh.mono fun _ h => by linarith
  have hv : ∀ᵐ x : ℝ, -c ≤ x := (gaussianReal_absolutelyContinuous' 0 (v := 1) one_ne_zero).ae_le ht
  have h0 : volume (Iio (-c)) = 0 := by
    simpa only [ae_iff,not_le,Iio] using hv
  rw [Real.volume_Iio] at h0
  exact ENNReal.top_ne_zero h0

end RegularCapacity.Brownian
end
