import Mathlib.MeasureTheory.Integral.Prod
import RegularCapacity.Columns.Tightness
import RegularCapacity.Columns.Support
import RegularCapacity.Columns.Join
import RegularCapacity.Columns.Mixture
import RegularCapacity.Positive.Equation

/-!
# The initial segment by linear interpolation of laws
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Columns

open MeasureTheory Filter Topology Set
open RegularCapacity.Positive
variable {u : ℝ}

theorem tent_weight : Weight tent :=
  ⟨cont_tent,fun _ hx => sub_nonneg.mpr (abs_le.mpr hx),tent_mass⟩

def Test.dilate (T : Test) (x : ℝ) : Test where
  f y := T.f (x*y)
  d y := T.d (x*y)*x
  dd y := T.dd (x*y)*x^2
  first y := by
    simpa only [Function.comp_def,mul_one] using
      (T.first (x*y)).comp y ((hasDerivAt_id' y).const_mul x)
  second y := by
    simpa only [Function.comp_def,mul_one,mul_assoc,sq] using
      ((T.second (x*y)).comp y ((hasDerivAt_id' y).const_mul x)).mul_const x
  continuous := (T.continuous.comp (continuous_const.mul continuous_id)).mul continuous_const

theorem tent_dilation (T : Test) (x : ℝ) :
    x^2*tent_weight.law.eval (fun y => T.dd (x*y)) =
      T.f (-x)+T.f x-2*T.f 0 := by
  have hh := tent_id (T.dilate x)
  rw [Weight.eval,mul_comm,← intervalIntegral.integral_mul_const]
  simpa only [Test.dilate,mul_neg_one,mul_one,mul_zero,mul_assoc] using hh

variable (M : Law)

def tilt (hu : 0 < M.moment) : Law where
  μ := M.μ.withDensity (fun x => ENNReal.ofReal (x^2/M.moment))
  probability := by
    constructor
    have hi : Integrable (fun x => x^2) M.μ := M.integrable (continuous_id.pow 2)
    rw [withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hi.div_const _)
        (.of_forall fun x => div_nonneg (sq_nonneg _) hu.le),
      integral_div]
    exact (congrArg ENNReal.ofReal (div_self hu.ne')).trans ENNReal.ofReal_one
  support := (withDensity_absolutelyContinuous _ _).ae_le M.support

theorem tilt_eval (hu : 0 < M.moment) (f : ℝ → ℝ) :
    (tilt M hu).eval f = (∫ x, x^2*f x ∂M.μ)/M.moment := by
  have hm : Measurable (fun x : ℝ => ENNReal.ofReal (x^2/M.moment)) := by fun_prop
  unfold Law.eval tilt
  dsimp only
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (.of_forall fun _ => ENNReal.ofReal_lt_top),← integral_div]
  apply integral_congr_ae
  exact .of_forall fun x => by
    dsimp only
    rw [ENNReal.toReal_ofReal (div_nonneg (sq_nonneg _) hu.le),smul_eq_mul,div_mul_eq_mul_div]

end RegularCapacity.Columns
end

/-!
# A probability law representing the integrated second derivative
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Columns

open MeasureTheory Filter Topology Set
open RegularCapacity.Positive
variable {u : ℝ}

variable (M N : Law)

def Law.product : Law where
  μ := (M.μ.prod N.μ).map (fun z => z.1*z.2)
  probability := ⟨by
    rw [Measure.map_apply (show Measurable (fun z : ℝ × ℝ => z.1*z.2) from measurable_fst.mul measurable_snd) MeasurableSet.univ,
      preimage_univ,measure_univ]⟩
  support := by
    apply (ae_map_iff (measurable_fst.mul measurable_snd).aemeasurable measurableSet_Icc).mpr
    apply (Measure.ae_prod_iff_ae_ae ((measurable_fst.mul measurable_snd)
      measurableSet_Icc)).mpr
    filter_upwards [M.support] with x hx
    filter_upwards [N.support] with y hy
    apply abs_le.mp
    change |x*y| ≤ 1
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr hx)).trans (abs_le.mpr hy)

theorem Law.product_eval {f : ℝ → ℝ} (hf : Continuous f) :
    (M.product N).eval f = M.eval (fun x => N.eval (fun y => f (x*y))) := by
  have hm : Measurable (fun z : ℝ × ℝ => z.1*z.2) := measurable_fst.mul measurable_snd
  have hi := (M.product N).integrable hf
  have hj := (integrable_map_measure hf.measurable.aestronglyMeasurable hm.aemeasurable).mp hi
  rw [Law.eval,Law.product]
  dsimp only
  rw [integral_map hm.aemeasurable hf.measurable.aestronglyMeasurable]
  exact integral_prod _ hj

theorem Law.tent_rate (hu : 0 < M.moment) (T : Test) :
    ((tilt M hu).product tent_weight.law).eval T.dd =
      2*(M.symm.eval T.f-T.f 0)/M.moment := by
  rw [Law.product_eval _ _ T.continuous,tilt_eval,M.average T.cont]
  simp only [tent_dilation]
  have hi := M.integrable T.cont
  have hj : Integrable (fun x => T.f (-x)) M.μ := M.integrable (T.cont.comp continuous_id.neg)
  have hj' : Integrable (fun x => T.f (-x) + T.f x) M.μ := hj.add hi
  rw [integral_sub hj' (integrable_const _),integral_add hj hi,
    integral_const,probReal_univ,one_smul]
  unfold Law.eval
  ring

end RegularCapacity.Columns
end

/-!
# A prefix for any symmetrized law, including the zero-length case
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Columns

open MeasureTheory Filter Topology Set
open RegularCapacity.Positive
variable {u : ℝ}

variable (M : Law)

def blend (u s : ℝ) := cut 0 1 (s/u)
theorem blend_range (u s : ℝ) : blend u s ∈ Icc 0 1 := cut_range zero_le_one _
theorem blend_mem (hu : 0 < u) {s : ℝ} (hs : s ∈ Icc 0 u) :
    blend u s = s/u := cut_eq ⟨div_nonneg hs.1 hu.le,(div_le_one hu).mpr hs.2⟩

def linearPrefix (hu : 0 < M.moment) : Path where
  state s := origin.mix M.symm (blend_range M.moment s)
  rate _ := (tilt M hu).product tent_weight.law
  continuous f hf := by
    simp only [Law.mix_eval _ _ _ hf]
    have h : Continuous (blend M.moment) :=
      (cut_cont 0 1).comp (continuous_id.div_const M.moment)
    exact ((continuous_const.sub h).mul continuous_const).add (h.mul continuous_const)
  measurable _ _ := measurable_const

theorem prefix_at (hu : 0 < M.moment) {s : ℝ} (hs : s ∈ Icc 0 M.moment)
    {f : ℝ → ℝ} (hf : Continuous f) :
    ((linearPrefix M hu).state s).eval f =
      (1-s/M.moment)*f 0 + s/M.moment*M.symm.eval f := by
  simp only [linearPrefix,Law.mix_eval _ _ _ hf,origin_eval,blend_mem hu hs]

theorem prefix_evolves (hu : 0 < M.moment) :
    Evolves (linearPrefix M hu) 1 0 M.moment := by
  intro T s hs
  rw [prefix_at M hu hs T.cont,prefix_at M hu (left_mem_Icc.mpr hu.le) T.cont]
  simp only [linearPrefix,M.tent_rate hu T,setIntegral_const,Real.volume_real_Ioc,sub_zero,
    max_eq_left hs.1,smul_eq_mul]
  ring

theorem prefix_exists (Q : Path) (hQ : (Q.state u).moment = u) :
    ∃ A : Path, Evolves A 1 0 u ∧ (A.state 0).moment = 0 ∧ Meets A Q.symm u := by
  let M := Q.state u
  have he : M.moment = u := hQ
  have hn : 0 ≤ M.moment := integral_nonneg fun _ => sq_nonneg _
  rcases hn.eq_or_lt with hz|hu
  · let A : Path := ⟨fun _ => M.symm,fun _ => origin,
      fun _ _ => continuous_const,fun _ _ => measurable_const⟩
    refine ⟨A,?_,?_,fun _ _ => rfl⟩
    · have h : u = 0 := he.symm.trans hz.symm
      intro T s hs
      have : s = 0 := le_antisymm (hs.2.trans_eq h) hs.1
      rw [this,sub_self,Ioc_self,setIntegral_empty,mul_zero]
    · exact (M.even (f := fun x => x^2) (continuous_id.pow 2) neg_sq).trans hz.symm
  refine ⟨linearPrefix M hu,he ▸ prefix_evolves M hu,?_,?_⟩
  · rw [Law.moment,prefix_at M hu (left_mem_Icc.mpr hu.le) (f := fun x => x^2) (continuous_id.pow 2)]
    norm_num
  intro f hf
  change ((linearPrefix M hu).state u).eval f = M.symm.eval f
  have h : u ∈ Icc 0 M.moment := ⟨hu.le.trans_eq he,he.ge⟩
  rw [prefix_at M hu h hf,← he,div_self hu.ne',sub_self,zero_mul,one_mul,zero_add]

end RegularCapacity.Columns
end
