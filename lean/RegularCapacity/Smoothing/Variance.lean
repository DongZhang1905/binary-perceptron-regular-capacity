import RegularCapacity.Smoothing.Kernel

/-!
# Exact Gaussian expression for the increase of the prediction energy
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Smoothing

open MeasureTheory Filter Topology Set
open Polarization Bridge Remaining
open ProbabilityTheory Projection RegularCapacity.Positive
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}
variable {B : NNReal → Ω → ℝ}
open Brownian Tightness
variable (H : IsPreBrownianReal B μ) {s t r : NNReal}
variable [IsProbabilityMeasure μ] {P : Columns.Path} {D : Lp ℝ 2 μ}
variable {q : NNReal}
variable {U f : ℝ → ℝ}

def spread (t q : NNReal) (f : ℝ → ℝ) (z : ℝ × ℝ) :=
  (f (z.1+z.2)-heat t q f z.1)^2

theorem spread_meas (t q : NNReal) (hf : Measurable f) : Measurable (spread t q f) :=
  ((hf.comp (measurable_fst.add measurable_snd)).sub
    ((heat_meas t q hf).comp measurable_fst)).pow_const 2

theorem gain (ht : t ≤ q) (hm : Measurable U) (h : Represents H D q U) :
    ‖(filtration H).predict q D-(filtration H).predict t D‖^2 =
      ∫ z, spread t q (shift U) z ∂(gaussianReal 0 t).prod (noise t q) := by
  rw [norm_sq,← pull (pair H ht) (spread_meas t q (f := shift U) (hm.sub measurable_id)).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [pred H h,before H ht hm h,
    Lp.coeFn_sub ((filtration H).predict q D) ((filtration H).predict t D)] with ω h₁ h₂ h₃
  simp only [h₃,Pi.sub_apply,h₁,h₂,Function.comp_apply,spread,two,delta,add_sub_cancel]

def center (v x : ℝ) := Real.sqrt (1-v^2)*x

def perturbed (f : ℝ → ℝ) (v : ℝ) (z : ℝ × ℝ) := f (center v z.1+v*z.2)

def variance (f : ℝ → ℝ) (v : ℝ) :=
  ∫ z, (perturbed f v z-marginal normal (perturbed f v) z.1)^2 ∂normal.prod normal

def Earlier (q t : NNReal) (v : ℝ) : Prop :=
  0 ≤ v ∧ v ≤ 1 ∧ (t:ℝ) = (q:ℝ)*(1-v^2)

variable {v : ℝ}

theorem Earlier.le (hv : Earlier q t v) : t ≤ q := by
  rw [← NNReal.coe_le_coe,hv.2.2]
  exact mul_le_of_le_one_right q.coe_nonneg (sub_le_self _ (sq_nonneg _))

theorem Earlier.right (hv : Earlier q t v) :
    MeasurePreserving (fun x : ℝ => Real.sqrt q*v*x) normal (noise t q) := by
  apply scale
  rw [mul_pow,Real.sq_sqrt q.coe_nonneg,NNReal.coe_sub hv.le,hv.2.2]
  ring

theorem Earlier.left (hv : Earlier q t v) :
    MeasurePreserving (fun x : ℝ => Real.sqrt q * center v x) normal (gaussianReal 0 t) := by
  have hv' : 0 ≤ 1-v^2 := by nlinarith [hv.1,hv.2.1]
  simp only [center,← mul_assoc]
  apply scale
  rw [mul_pow,Real.sq_sqrt q.coe_nonneg,Real.sq_sqrt hv',hv.2.2]

theorem scaled (hv : Earlier q t v) (hm : Measurable U) :
    (∫ z, spread t q (shift U) z ∂(gaussianReal 0 t).prod (noise t q)) =
      variance (displacement q U) v := by
  rw [← pull (hv.left.prod hv.right) (spread_meas t q (f := shift U) (hm.sub measurable_id)).aestronglyMeasurable]
  unfold variance
  apply integral_congr_ae
  apply Eventually.of_forall
  rintro ⟨x,y⟩
  have h (b : ℝ) : Real.sqrt q * center v x + Real.sqrt q*v*b =
      Real.sqrt q*(center v x + v*b) := by ring
  have hs : Measurable (fun b => shift U (Real.sqrt q * center v x+b)) :=
    (hm.sub measurable_id).comp (measurable_const.add measurable_id)
  have he := pull hv.right hs.aestronglyMeasurable
  simp only [spread,heat,Prod.map_apply,marginal,perturbed,displacement,← he,h]

theorem error_change (hv : Earlier q t v) (hm : Measurable U) (h : Represents H D q U) :
    row H D t-row H D q = threshold (natural H) (endpoint H)*variance (displacement q U) v := by
  unfold row
  rw [← mul_sub,← step_energy _ (NNReal.coe_le_coe.2 hv.le),gain H hv.le hm h,scaled hv hm]

end RegularCapacity.Smoothing
end
