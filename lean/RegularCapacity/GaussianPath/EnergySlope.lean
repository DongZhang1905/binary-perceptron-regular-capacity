import RegularCapacity.GaussianPath.EmpiricalIto
import RegularCapacity.Step.Peak

/-!
# Gradient of the normalized squared output and its dimension dependence
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open ProbabilityTheory Obstruction Matrix Spectral
open scoped Real
universe u
variable (e : Experiment.{u}) {s t : ℝ}
open Step
variable {R B : ℝ}
open Tensor (gaussian)
open Canonical (observations)

def sizeAt (t : ℝ) (A : e.Mat) := energy (value e t A)/e.n

def sizeDer (t : ℝ) (A : e.Mat) (i : Index e) :=
  (∑ j, 2 * row e t j A * (grad e t j i A * √t))/e.n

theorem size_meas (t : ℝ) : Measurable (sizeAt e t) :=
  (Finset.measurable_sum _ fun j _ => (row_meas e t j).pow_const 2).div_const _

theorem size_range (t : ℝ) (A : e.Mat) : sizeAt e t A ∈ Icc (0:ℝ) 1 := by
  have hh := bounded_vector (fun j => row_bound e t j A)
  rw [e.card_n,one_pow,mul_one] at hh
  exact ⟨div_nonneg (energy_nonneg _) e.n_pos.le,(div_le_one e.n_pos).2 hh⟩

theorem size_deriv (ht : t < 1) (z : Index e → ℝ) (i : Index e) :
    HasDerivAt (fun x : ℝ => sizeAt e t (step e 0 √t (z + x • Pi.single i 1)))
      (sizeDer e t (step e 0 √t z) i) 0 := by
  have h (j) (_ : j ∈ Finset.univ) := (spatial e ht j 0 √t z i).pow 2
  have hh := (HasDerivAt.fun_sum h).div_const e.n
  simpa only [Nat.cast_ofNat,Nat.reduceSub,pow_one,zero_smul,add_zero] using! hh

theorem der_meas (t : ℝ) (i : Index e) : Measurable (fun A => sizeDer e t A i) :=
  (Finset.measurable_sum _ fun j _ => (measurable_const.mul (row_meas e t j)).mul
    ((grad_meas e t j i).mul measurable_const)).div_const _

theorem der_energy (hs : 0 ≤ t) (ht : t < 1) (A : e.Mat) :
    energy (sizeDer e t A) ≤ 4 * e.L^2/e.n := by
  let J := HeatSpace.V e.n e.F √(1-t) (√e.n • A)
  have h : Bound Jᵀ (e.L^2) :=
    jacobian_bound e.n_pos e.nonneg ((continuous_const_smul _).measurable.comp
      (obs_meas e 1)) e.lip (at_matrix e ht A)
  have hv := (h (value e t A)).trans (mul_le_mul_of_nonneg_left
    (show energy (value e t A) ≤ e.n from (div_le_one e.n_pos).mp (size_range e t A).2)
    (sq_nonneg _))
  have he : sizeDer e t A = (2*√t/e.n) • (Jᵀ *ᵥ value e t A) := by
    ext i
    simp only [sizeDer,Pi.smul_apply,smul_eq_mul,mulVec,dotProduct,transpose_apply,
      Finset.sum_div,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change 2 * value e t A j * (J j i * √t) / e.n = _
    ring
  rw [he,energy_smul]
  refine (mul_le_mul_of_nonneg_left hv (sq_nonneg _)).trans ?_
  rw [div_pow,mul_pow,Real.sq_sqrt hs]
  have := e.n_pos
  calc
    _ ≤ 2^2*1/e.n^2*(e.L^2*e.n) := by gcongr
    _ = _ := by field_simp; ring

end RegularCapacity.GaussianPath
end

/-!
# The deterministic clock of the column martingale
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open ProbabilityTheory Obstruction Matrix Spectral
open scoped Real
universe u
variable (e : Experiment.{u}) {s t : ℝ}
open Step
variable {R B : ℝ}
open Tensor (gaussian)
open Canonical (observations)

def magnitude (t : ℝ) := sizeAt e t ∘ Y e t
def meanSize (t : ℝ) := ∫ w, magnitude e t w ∂law e
def distanceSq (s t : ℝ) (w : Sample e) := energy (output e t w-output e s w)/e.n

theorem mag_range (t : ℝ) (w : Sample e) : magnitude e t w ∈ Icc (0:ℝ) 1 :=
  size_range e t _

theorem mag_l2 (t : ℝ) : MemLp (magnitude e t) 2 (law e) :=
  MemLp.of_bound ((size_meas e t).comp (obs_meas e t)).aestronglyMeasurable 1
    (.of_forall fun w => (Real.norm_of_nonneg (mag_range e t w).1).le.trans (mag_range e t w).2)

theorem mag_cont (w : Sample e) : Continuous (fun u => magnitude e u w) :=
  (continuous_finsetSum _ fun j _ => (continuous e w j).pow 2).div_const e.n

theorem mean_range (t : ℝ) : meanSize e t ∈ Icc (0:ℝ) 1 := by
  refine ⟨integral_nonneg (fun w => (mag_range e t w).1),?_⟩
  exact (integral_mono ((mag_l2 e t).integrable one_le_two) (integrable_const (1:ℝ))
    (fun w => (mag_range e t w).2)).trans (by simp)

theorem meanSize_eq (t : ℝ) : meanSize e t = (∑ j, height e j t)/e.n := by
  change (∫ w, (∑ j, X e j t w ^ 2)/e.n ∂law e) = _
  rw [integral_div,integral_finsetSum _ (fun j _ => (X_l2 e j t).integrable_sq)]
  rfl

theorem mean_cont : Continuous (meanSize e) := by
  simp_rw [funext (meanSize_eq e)]
  exact (continuous_finsetSum _ fun j _ => height_cont e j).div_const _

theorem delta_sq (j : Fin e.cols) (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1) :
    second (law e) (X e j t-X e j s) = height e j t - height e j s := by
  have he := transfer (info_le e s) (X := X e j s) (Y := X e j t)
    (adapted e s j).stronglyMeasurable ((X_l2 e j t).integrable one_le_two)
    ((X_l2 e j s).integrable_mul (X_l2 e j t))
    (show (law e)[X e j t | info e s] =ᵐ[law e] X e j s from
      tower e ⟨hs,ht.trans hr⟩ ⟨hs.trans ht,hr⟩ ht j)
  rw [minus (X_l2 e j t) (X_l2 e j s),swap,he,self,
    show ∀ a b : ℝ, a-2*b+b = a-b by intros; ring]
  rfl

theorem distance_int (s t : ℝ) : Integrable (distanceSq e s t) (law e) :=
  (integrable_finsetSum _ fun j _ =>
    ((X_l2 e j t).sub (X_l2 e j s)).integrable_sq).div_const e.n

theorem distance_mean (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1) :
    (∫ w, distanceSq e s t w ∂law e) = meanSize e t - meanSize e s := by
  change (∫ w, (∑ j, (X e j t-X e j s) w ^ 2)/e.n ∂law e) = _
  rw [integral_div,integral_finsetSum _ (fun j _ => ((X_l2 e j t).sub
    (X_l2 e j s)).integrable_sq),meanSize_eq,meanSize_eq,← sub_div,← Finset.sum_sub_distrib]
  exact congrArg (· /e.n) (Finset.sum_congr rfl fun j _ => delta_sq e j hs ht hr)

theorem mean_mono : MonotoneOn (meanSize e) (Icc 0 1) := by
  intro s hs t ht h
  rw [← sub_nonneg,← distance_mean e hs.1 h ht.2]
  exact integral_nonneg fun _ => div_nonneg (energy_nonneg _) e.n_pos.le

end RegularCapacity.GaussianPath
end

/-!
# Concentration of the realized column energy about its deterministic clock
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open ProbabilityTheory Obstruction Matrix Spectral
open scoped Real
universe u
variable (e : Experiment.{u}) {s t : ℝ}
open Step
variable {R B : ℝ}
open Tensor (gaussian)
open Canonical (observations)

theorem law_from_zero (ht : 0 ≤ t) :
    IdentDistrib (Y e t) (step e 0 √t) (law e) (gaussian (Index e)) := by
  refine ⟨(obs_meas e t).aemeasurable,(step_cont e 0 _).measurable.aemeasurable,?_⟩
  have he : Y e t =ᵐ[law e] diff e 0 t := by
    filter_upwards [starts_zero e] with w hw
    simp [diff,hw]
  rw [Measure.map_congr he,diff_map e le_rfl ht,sub_zero]
  rw [show step e 0 √t = shock e √t by ext z; simp [step]]

theorem dispersion (hs : 0 ≤ t) (ht : t < 1) :
    variance (magnitude e t) (law e) ≤ 4*e.L^2/e.n := by
  let d (i : Index e) (z : Index e → ℝ) := sizeDer e t (step e 0 √t z) i
  have he (z) : (∑ i, d i z ^ 2) ≤ 4*e.L^2/e.n := der_energy e hs ht _
  have hm (i) : Measurable (d i) := (der_meas e t i).comp (step_cont e _ _).measurable
  have hb (i z) : ‖d i z‖ ≤ √(4*e.L^2/e.n) := by
    rw [Real.norm_eq_abs,← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt ((Finset.single_le_sum (s := Finset.univ) (f := fun i => d i z ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans (he z))
  have hi (i) (_ : i ∈ Finset.univ) :=
    (show MemLp (d i) 2 (gaussian (Index e)) from
      MemLp.of_bound (hm i).aestronglyMeasurable _ (.of_forall (hb i))).integrable_sq
  have hu (z) : ‖(sizeAt e t ∘ step e 0 √t) z‖ ≤ 1 :=
    (Real.norm_of_nonneg (size_range e t _).1).le.trans (size_range e t _).2
  rw [magnitude,((law_from_zero e hs).comp (size_meas e t)).variance_eq]
  refine (Tensor.poincare ((size_meas e t).comp (step_cont e 0 √t).measurable) hu
    hm hb (size_deriv e ht)).trans ?_
  rw [← integral_finsetSum _ hi]
  exact (integral_mono (integrable_finsetSum _ hi) (integrable_const _) he).trans (by simp)

def centeredSize (t : ℝ) (w : Sample e) := magnitude e t w - meanSize e t

theorem centered_l2 (t : ℝ) : MemLp (centeredSize e t) 2 (law e) :=
  (mag_l2 e t).sub (memLp_const _)

theorem centered_cont : Continuous (fun u => second (law e) (centeredSize e u)) := by
  refine continuous_of_dominated (bound := fun _ => 1)
    (fun u => (centered_l2 e u).integrable_sq.aestronglyMeasurable)
    (fun u => .of_forall fun w => ?_) (integrable_const _)
    (.of_forall fun w => ((mag_cont e w).sub (mean_cont e)).pow 2)
  have h : ‖centeredSize e u w‖ ≤ 1 := by
    rw [Real.norm_eq_abs,centeredSize,abs_le]
    obtain ⟨hl,hh⟩ := mag_range e u w
    obtain ⟨ha,hb⟩ := mean_range e u
    constructor <;> linarith
  rw [norm_pow]
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (by norm_num)

theorem centered_size (hs : 0 ≤ t) (ht : t ≤ 1) :
    second (law e) (centeredSize e t) ≤ 4*e.L^2/e.n := by
  have hh (v : ℝ) (hv : 0 ≤ v) (ht' : v < 1) :
      second (law e) (centeredSize e v) ≤ 4*e.L^2/e.n := by
    have h := dispersion e hv ht'
    rwa [variance_eq_integral (mag_l2 e v).aemeasurable] at h
  rcases ht.eq_or_lt with rfl|h
  · apply le_of_tendsto ((centered_cont e).continuousWithinAt (s := Iio (1:ℝ))).tendsto
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with v hv
    exact hh _ hv.1.le hv.2
  exact hh t hs h

end RegularCapacity.GaussianPath
end

/-!
# Fluctuations of normalized squared displacement for any two deterministic times
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open ProbabilityTheory Obstruction Matrix Spectral
open scoped Real
universe u
variable (e : Experiment.{u}) {s t : ℝ}
open Step
variable {R B : ℝ}
open Tensor (gaussian)
open Canonical (observations)

def linearPart (s t : ℝ) :=
  (2/e.n) • ∑ j, X e j s * (X e j t-X e j s)

theorem linear_two (s t : ℝ) : MemLp (linearPart e s t) 2 (law e) :=
  (memLp_finsetSum' _ fun j _ => (X_top e j s).mul
    ((X_l2 e j t).sub (X_l2 e j s))).const_smul _

theorem linear_bound (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1) :
    second (law e) (linearPart e s t) ≤ 4*e.L^2/e.n := by
  have := e.n_pos
  rcases ht.eq_or_lt with rfl|hh
  · simp only [linearPart,sub_self,mul_zero,Finset.sum_const_zero,smul_zero,
      second,Pi.zero_apply,zero_pow (by decide : 2 ≠ 0),integral_zero]
    positivity
  have hv := column_weighted e (x := fun j => X e j s) hs ht hr (hh.trans_le hr)
    (fun j => (adapted e s j).stronglyMeasurable) (fun j w => bounded e s w j)
  rw [linearPart,second_scaling]
  have hc := hv.trans (mul_le_of_le_one_left (column_tested e 1).nonneg
    ((sub_le_self _ hs).trans hr))
  refine (mul_le_mul_of_nonneg_left hc (sq_nonneg _)).trans ?_
  unfold columnRate
  apply le_of_eq
  field_simp
  ring

def centeredDist (s t : ℝ) (w : Sample e) :=
  distanceSq e s t w - (meanSize e t-meanSize e s)

theorem centered_dist_eq (s t : ℝ) :
    centeredDist e s t = centeredSize e t-centeredSize e s-linearPart e s t := by
  ext w
  have he : energy (output e t w-output e s w) = energy (output e t w) -
      energy (output e s w) - 2*∑ j, X e j s w * (X e j t w-X e j s w) := by
    simp only [energy,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by simp only [Pi.sub_apply,X]; ring
  simp only [centeredDist,distanceSq,he,Pi.sub_apply,linearPart,Pi.smul_apply,smul_eq_mul,
    Finset.sum_apply,Pi.mul_apply,centeredSize]
  change (energy (output e t w) - energy (output e s w) - _)/_ - _ =
    (energy (output e t w)/e.n-_)-(energy (output e s w)/e.n-_)-_
  ring

theorem centered_dist_two (s t : ℝ) : MemLp (centeredDist e s t) 2 (law e) := by
  rw [centered_dist_eq]
  exact ((centered_l2 e t).sub (centered_l2 e s)).sub (linear_two e s t)

theorem centered_distance (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1) :
    second (law e) (centeredDist e s t) ≤ 40*e.L^2/e.n := by
  rw [centered_dist_eq]
  refine (second_sub ((centered_l2 e t).sub (centered_l2 e s)) (linear_two e s t)).trans ?_
  rw [show 40*e.L^2/e.n = 10*(4*e.L^2/e.n) by ring]
  linarith only [second_sub (centered_l2 e t) (centered_l2 e s),centered_size e hs (ht.trans hr),
    centered_size e (hs.trans ht) hr,linear_bound e hs ht hr]

end RegularCapacity.GaussianPath
end

/-!
# The submartingale test for squared displacement from any prescribed start
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open ProbabilityTheory Obstruction Matrix Spectral
open scoped Real
universe u
variable (e : Experiment.{u}) {s t : ℝ}
open Step
variable {R B : ℝ}
open Tensor (gaussian)
open Canonical (observations)
variable {u : ℝ} {W : Sample e → ℝ}

theorem dist_known (ht : s ≤ t) : StronglyMeasurable[info e t] (distanceSq e s t) := by
  have h (j) : StronglyMeasurable[info e t] (X e j t-X e j s) :=
    (adapted e t j).stronglyMeasurable.sub ((adapted e s j).stronglyMeasurable.mono (info_mono e ht))
  have he : distanceSq e s t = (∑ j, (X e j t-X e j s)^2) / (fun _ => e.n) := by
    ext w
    simp only [distanceSq,energy,Pi.sub_apply,Pi.div_apply,Finset.sum_apply,Pi.pow_apply,X]
  rw [he]
  exact (Finset.stronglyMeasurable_sum _ (fun j _ => (h j).pow 2)).div stronglyMeasurable_const

theorem dist_cont (w : Sample e) (s : ℝ) : Continuous (fun u => distanceSq e s u w) :=
  (continuous_finsetSum _ fun j _ => ((continuous e w j).sub continuous_const).pow 2).div_const _

theorem dist_two (s t : ℝ) : MemLp (distanceSq e s t) 2 (law e) := by
  simpa only [centeredDist,Pi.add_def,sub_add_cancel] using
    (centered_dist_two e s t).add (memLp_const (meanSize e t-meanSize e s))

def advancePart (s u t : ℝ) := (2/e.n) • ∑ j, (X e j u-X e j s) * (X e j t-X e j u)

theorem advance_two (s u t : ℝ) : MemLp (advancePart e s u t) 2 (law e) :=
  (memLp_finsetSum' _ fun j _ => ((X_top e j u).sub (X_top e j s)).mul
    ((X_l2 e j t).sub (X_l2 e j u))).const_smul _

theorem advance_zero (hs : 0 ≤ s) (hu : s ≤ u) (ht : u ≤ t) (hr : t ≤ 1)
    (hk : StronglyMeasurable[info e u] W) (hi : MemLp W 2 (law e)) :
    pair (law e) W (advancePart e s u t) = 0 := by
  rcases ht.eq_or_lt with rfl|hlt
  · simp [advancePart,Step.pair]
  refine Step.orthogonal (info_le e u) hk hi (advance_two e s u t) ?_
  let A := fun j => X e j u-X e j s
  let D := fun j => X e j t-X e j u
  have ha (j) : StronglyMeasurable[info e u] (A j) :=
    (adapted e u j).stronglyMeasurable.sub ((adapted e s j).stronglyMeasurable.mono (info_mono e hu))
  have hh (j) (_ : j ∈ Finset.univ) : Integrable (A j * D j) (law e) :=
    (((X_top e j u).sub (X_top e j s)).mul
      ((X_l2 e j t).sub (X_l2 e j u))).integrable one_le_two
  have he := sums_zero hh (fun j hj => times_zero (ha j)
    (((X_l2 e j t).sub (X_l2 e j u)).integrable one_le_two) (hh j hj)
    ((column_tested e 1).center j (hs.trans hu) ht hr (hlt.trans_le hr)))
  refine (condExp_smul (2/e.n) (∑ j, A j * D j) (info e u)).trans ?_
  exact he.mono fun w hw => by rw [Pi.smul_apply,hw,Pi.zero_apply,smul_zero]

theorem advance_le (s u t : ℝ) (w : Sample e) :
    distanceSq e s u w + advancePart e s u t w ≤ distanceSq e s t w := by
  have he : energy (output e u w-output e s w) +
      2*(∑ j, (X e j u w-X e j s w)*(X e j t w-X e j u w)) ≤
      energy (output e t w-output e s w) := by
    simp only [energy,Finset.mul_sum,← Finset.sum_add_distrib,X,Pi.sub_apply]
    exact Finset.sum_le_sum fun j _ => by nlinarith [sq_nonneg (output e t w j-output e u w j)]
  simp only [distanceSq,advancePart,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,Pi.mul_apply,Pi.sub_apply]
  rw [div_mul_eq_mul_div,← add_div]
  exact div_le_div_of_nonneg_right he e.n_pos.le

end RegularCapacity.GaussianPath
end

/-!
# A dimension-uniform maximal estimate for squared column displacement
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open ProbabilityTheory Obstruction Matrix Spectral
open scoped Real
universe u
variable (e : Experiment.{u}) {s t : ℝ}
open Step
variable {R B : ℝ}
open Tensor (gaussian)
open Canonical (observations)
variable {u : ℝ} {W : Sample e → ℝ}

def distExcess (s t u : ℝ) (w : Sample e) :=
  distanceSq e s u w - (meanSize e t-meanSize e s)

def distPeak (s t : ℝ) := upperPeak (distExcess e s t) s t

theorem excess_cont (w : Sample e) (s t : ℝ) :
    ContinuousOn (fun u => distExcess e s t u w) (Icc s t) :=
  ((dist_cont e w s).sub continuous_const).continuousOn

theorem excess_dominated (hs : 0 ≤ s) (hr : t ≤ 1) :
    Dominates (law e) (info e) (distExcess e s t) (centeredDist e s t) s t := by
  refine ⟨fun _ _ h => info_mono e h,centered_dist_two e s t,?_,?_,?_⟩
  · intro v hv
    exact (dist_known e hv.1).sub stronglyMeasurable_const
  · intro v _
    exact (dist_two e s v).sub (memLp_const _)
  intro v hv W hk hi hp
  have hh : MemLp (distExcess e s t v) 2 (law e) := (dist_two e s v).sub (memLp_const _)
  have ha := advance_two e s v t
  have he := advance_zero e hs hv.1 hv.2 hr hk hi
  have hl : Step.pair (law e) W (distExcess e s t v + advancePart e s v t) ≤
      Step.pair (law e) W (centeredDist e s t) := by
    refine integral_mono (hi.integrable_mul (hh.add ha))
      (hi.integrable_mul (centered_dist_two e s t)) (fun w => ?_)
    simp only [Pi.mul_apply,Pi.add_apply,distExcess,centeredDist]
    exact mul_le_mul_of_nonneg_left (by linarith only [advance_le e s v t w]) (hp w)
  rwa [Step.add hi hh ha,he,add_zero] at hl

theorem peak_displacement (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1) :
    MemLp (distPeak e s t) 2 (law e) ∧ second (law e) (distPeak e s t) ≤ 160*e.L^2/e.n := by
  obtain ⟨hi,hb⟩ := (excess_dominated e hs hr).maximal ht (fun w => excess_cont e w s t)
  exact ⟨hi,hb.trans ((mul_le_mul_of_nonneg_left (centered_distance e hs ht hr)
    (by norm_num : (0:ℝ) ≤ 4)).trans (le_of_eq (by ring)))⟩

theorem displacement_le (hu : u ∈ Icc s t) (w : Sample e) :
    distanceSq e s u w ≤ meanSize e t-meanSize e s + distPeak e s t w := by
  have hh := le_upperPeak (F := distExcess e s t) (excess_cont e w s t) hu
  rw [add_comm,← sub_le_iff_le_add]
  exact hh

variable {a : ℝ} {E : ℕ → Experiment.{u}}

theorem displacement_zero (h : Regime Gaussian.design a E) {l r : ℕ → ℝ}
    (hs : ∀ i, 0 ≤ l i) (ht : ∀ i, l i ≤ r i) (hr : ∀ i, r i ≤ 1) :
    Tendsto (fun i => second (law (E i)) (distPeak (E i) (l i) (r i))) atTop (𝓝 0) := by
  have he := (sublinear h).const_mul 160
  rw [mul_zero] at he
  exact squeeze_zero (fun _ => second_nonneg _) (fun i =>
    (peak_displacement (E i) (hs i) (ht i) (hr i)).2.trans (le_of_eq (mul_div_assoc ..))) he

end RegularCapacity.GaussianPath
end
