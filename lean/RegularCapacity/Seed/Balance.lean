import RegularCapacity.Slide.Sparse
import RegularCapacity.Panel.Law

/-!
# A balanced sign driven by the last Brownian observation
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Seed

open MeasureTheory Filter Topology Set
open ProbabilityTheory ScalarClock
open Stochastic (Integrand ito)
open scoped InnerProductSpace
open MathFin.FilteredIto.CommonPredictable
open Noise (Space head)
open Warp (Clock)
open RegularCapacity.Positive (endpoint endpoint_ae)
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : NNReal → Ω → ℝ} (H : IsPreBrownianReal W μ) {s t : ℝ}
open Pulse (Trial Batch)

def sign (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

theorem measurable : Measurable sign :=
  Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const measurable_const

theorem range (x : ℝ) : sign x ∈ ({-1,1} : Set ℝ) := by
  unfold sign
  split <;> simp

theorem abs (x : ℝ) : sign x * x = |x| := by
  by_cases h : 0 ≤ x
  · simp [h,sign,abs_of_nonneg h]
  simp [h,sign,abs_of_neg (lt_of_not_ge h)]

theorem rev {x : ℝ} (hx : x ≠ 0) : sign (-x) = -sign x := by
  rcases lt_or_gt_of_ne hx with h|h
  · simp [sign,h.not_ge,h.le]
  simp [sign,h.le,h.not_ge]

omit [IsProbabilityMeasure μ] in
theorem nonzero : ∀ᵐ ω ∂μ, endpoint H ω ≠ 0 := by
  have hs : MeasurePreserving (⇑(endpoint H)) μ Smoothing.normal :=
    ⟨(Lp.stronglyMeasurable _).measurable,((H.hasLaw_eval 1).congr (endpoint_ae H)).map_eq⟩
  have hn : ∀ᵐ x ∂Smoothing.normal, x ≠ 0 := by
    simp only [ae_iff,ne_eq,not_not]
    exact gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_singleton (0:ℝ))
  exact hs.quasiMeasurePreserving.ae hn

theorem sign_mem : MemLp (fun ω => sign (endpoint H ω)) 2 μ := by
  have hm := measurable.comp (Lp.stronglyMeasurable (endpoint H)).measurable
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  apply (integrable_const (1:ℝ)).congr
  refine Eventually.of_forall fun ω => ?_
  change 1 = sign (endpoint H ω)^2
  unfold sign
  split <;> norm_num

def final : Lp ℝ 2 μ := (sign_mem H).toLp _

theorem final_ae : ⇑(final H) =ᵐ[μ] fun ω => sign (endpoint H ω) := MemLp.coeFn_toLp _

theorem zero : (∫ ω, final H ω ∂μ) = 0 := by
  have hx := (H.hasLaw_eval 1).congr (endpoint_ae H)
  have hy : HasLaw (fun ω => -endpoint H ω) (gaussianReal 0 1) μ := by
    apply (H.neg.hasLaw_eval 1).congr
    filter_upwards [endpoint_ae H] with ω hw
    exact congrArg Neg.neg hw
  have ht := (hx.integral_comp (f := sign) measurable.aestronglyMeasurable).trans
    (hy.integral_comp (f := sign) measurable.aestronglyMeasurable).symm
  have hi : (fun ω => sign (-endpoint H ω)) =ᵐ[μ] fun ω => -sign (endpoint H ω) :=
    (nonzero H).mono fun _ h => rev h
  simp only [Function.comp_apply] at ht
  rw [integral_congr_ae hi,integral_neg] at ht
  rw [integral_congr_ae (final_ae H)]
  linarith only [ht]

theorem revealed : final H ∈ (Bridge.filtration H).space 1 := by
  have hu := Noise.known H (right_mem_Icc.mpr zero_le_one) (Noise.head_early 1)
  rw [Noise.last] at hu
  have hm : AEStronglyMeasurable[(Positive.natural H).sigma 1] (⇑(endpoint H)) μ :=
    mem_lpMeas_iff_aestronglyMeasurable.mp hu
  obtain ⟨f,hf,he⟩ := hm
  exact mem_lpMeas_iff_aestronglyMeasurable.mpr
    ⟨sign ∘ f,(measurable.comp hf.measurable).stronglyMeasurable,
      (final_ae H).trans (he.fun_comp sign)⟩

def coin : Trial μ where
  path := W
  valid := H
  X := final H
  known := revealed H
  sign := (final_ae H).mono fun _ h => h.symm ▸ range _
  centered := zero H

end RegularCapacity.Seed
end

/-!
# The mean speed of the sign is a nonzero constant
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Seed

open MeasureTheory Filter Topology Set
open ProbabilityTheory ScalarClock
open Stochastic (Integrand ito)
open scoped InnerProductSpace
open MathFin.FilteredIto.CommonPredictable
open Noise (Space head)
open Warp (Clock)
open RegularCapacity.Positive (endpoint endpoint_ae)
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : NNReal → Ω → ℝ} (H : IsPreBrownianReal W μ) {s t : ℝ}
open Pulse (Trial Batch)

theorem nondegenerate : ⟪final H,endpoint H⟫_ℝ ≠ 0 := by
  rw [Response.pairing (final_ae H) (W := endpoint H) .rfl]
  simp only [abs]
  intro h
  have he := (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _)
    ((Lp.memLp (endpoint H)).integrable (by norm_num)).abs).mp h
  obtain ⟨ω,hω,hh⟩ := (he.and (nonzero H)).exists
  exact hh (abs_eq_zero.mp hω)

theorem orthogonal (u : Space) (hu : ⟪head 1,u⟫_ℝ = 0) :
    ⟪(coin H).speed,u⟫_ℝ = 0 := by
  have hj := (Noise.family H (Noise.integrate H) (Noise.integrate_mem H)).hasGaussianLaw_prodMk
    (s := head 1) (t := u)
  have hc := Noise.cov H (Noise.integrate_mem H (head 1)) (Noise.integrate_mem H u)
  rw [(Noise.integrate H).inner_map_map,hu] at hc
  have hi := hj.indepFun_of_covariance_eq_zero hc
  rw [Noise.last] at hi
  have hh := (hi.comp measurable measurable_id).integral_mul_eq_mul_integral
    (measurable.comp (Lp.stronglyMeasurable _).measurable).aestronglyMeasurable
    (Lp.stronglyMeasurable _).aestronglyMeasurable
  rw [Pulse.Trial.cov]
  change ⟪final H,Noise.integrate H u⟫_ℝ = _
  rw [Response.pairing (final_ae H) (W := Noise.integrate H u) .rfl]
  simp only [Function.comp_def,id_eq,Noise.expected,mul_zero] at hh
  exact hh

def amplitude := ⟪final H,endpoint H⟫_ℝ

theorem constant : (coin H).speed = amplitude H • head 1 := by
  have h1 := right_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  apply sub_eq_zero.mp
  apply Noise.zero
  intro t ht
  have hu : ⟪head 1,head t - t • head 1⟫_ℝ = 0 := by
    rw [inner_sub_right,real_inner_smul_right,Noise.head_cov h1 ht,
      Noise.head_cov h1 h1,min_eq_right ht.2,min_self,mul_one,sub_self]
  have hh := orthogonal H _ hu
  rw [inner_sub_right,real_inner_smul_right,(coin H).cov (head 1)] at hh
  change ⟪(coin H).speed,head t⟫_ℝ - t * ⟪final H,Noise.integrate H (head 1)⟫_ℝ = 0 at hh
  rw [Noise.last] at hh
  rw [inner_sub_left,real_inner_smul_left,Noise.head_cov h1 ht,min_eq_right ht.2,
    amplitude,mul_comm]
  exact hh

theorem positive : ∀ᵐ t ∂timeMeasure, 0 < (coin H).clock.d t := by
  have hh := (coin H).square
  rw [constant] at hh
  filter_upwards [hh,Lp.coeFn_smul (amplitude H) (head 1),Noise.head_ae 1,domain]
    with t ht hv he hu
  rw [hv,Pi.smul_apply,he,indicator_of_mem (show t ∈ Iic (1:ℝ) from hu.2),
    smul_eq_mul,mul_one] at ht
  exact (sq_pos_of_ne_zero (nondegenerate H)).trans_le ht

end RegularCapacity.Seed
end
