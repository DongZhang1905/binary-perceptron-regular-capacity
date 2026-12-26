import RegularCapacity.Precision.Oracle

/-!
# The standard normal distribution function without an inverse-CDF algorithm
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Bits

open MeasureTheory Filter Topology Set
open ProbabilityTheory Spectral Sampling Replacement Empirical Readout Obstruction Precision
open Smoothing (normal)
open scoped Real
variable {p q k n m : ℕ} {t u x y a b ε δ : ℝ}

def distFn (x : ℝ) := normal.real (Iio x)
def lower (t : ℝ) : ℝ → ℝ := (Iio t).indicator 1

theorem lower_integral (x : ℝ) : ∫ y, lower x y ∂normal = distFn x :=
  integral_indicator_one measurableSet_Iio

theorem lower_limit {l : Filter ℝ} [l.IsCountablyGenerated] {f : ℝ → ℝ}
    (h : ∀ᵐ y ∂normal, Tendsto (fun x => lower x y) l (𝓝 (f y))) :
    Tendsto distFn l (𝓝 (∫ y, f y ∂normal)) := by
  have hm (x : ℝ) : AEStronglyMeasurable (lower x) normal :=
    (measurable_const.indicator measurableSet_Iio).aestronglyMeasurable
  have hb (x : ℝ) : ∀ᵐ y ∂normal, ‖lower x y‖ ≤ (1:ℝ) := by
    apply Eventually.of_forall
    intro y
    by_cases hy : y ∈ Iio x <;> simp [lower,hy]
  have ht := tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
    (Eventually.of_forall hm) (Eventually.of_forall hb) (integrable_const _) h
  simpa only [lower_integral] using ht

theorem continuous_cdf : Continuous distFn := by
  apply continuous_iff_continuousAt.mpr
  intro x
  unfold ContinuousAt
  rw [← lower_integral x]
  apply lower_limit
  have hn : ∀ᵐ y ∂normal, y ≠ x := by
    rw [ae_iff]
    simp only [not_not,ofPred_eq_eq_singleton]
    exact gaussianReal_absolutelyContinuous 0 (by norm_num : (1:NNReal) ≠ 0) (measure_singleton x)
  filter_upwards [hn] with y hy
  apply tendsto_const_nhds.congr'
  rcases lt_or_gt_of_ne hy with h|h
  · filter_upwards [lt_mem_nhds h] with z hz
    simp [lower,mem_Iio.mpr h,mem_Iio.mpr hz]
  filter_upwards [gt_mem_nhds h] with z hz
  simp [lower,not_lt.mpr h.le,not_lt.mpr hz.le]

theorem top : Tendsto distFn atTop (𝓝 1) := by
  have ht : (∫ _ : ℝ, (1:ℝ) ∂normal) = 1 := by simp
  rw [← ht]
  apply lower_limit
  apply Eventually.of_forall
  intro y
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop y] with x hx
  simp [lower,hx]

theorem bot : Tendsto distFn atBot (𝓝 0) := by
  have ht : (∫ _ : ℝ, (0:ℝ) ∂normal) = 0 := by simp
  rw [← ht]
  apply lower_limit
  apply Eventually.of_forall
  intro y
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_lt_atBot y] with x hx
  simp [lower,not_lt.mpr hx.le]

end RegularCapacity.Bits
end

/-!
# Uniform thresholds and inverse quantiles
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Bits

open MeasureTheory Filter Topology Set
open ProbabilityTheory Spectral Sampling Replacement Empirical Readout Obstruction Precision
open Smoothing (normal)
open scoped Real
variable {p q k n m : ℕ} {t u x y a b ε δ : ℝ}

theorem strict_cdf : StrictMono distFn := by
  intro x y h
  have hh : 0 < normal (Ioo x y) := by
    apply lt_of_le_of_ne bot_le
    intro he
    have hz := gaussianReal_absolutelyContinuous' 0 (by norm_num : (1:NNReal) ≠ 0) he.symm
    rw [Real.volume_Ioo] at hz
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr h)).ne' hz
  have hp : 0 < normal.real (Ioo x y) := ENNReal.toReal_pos hh.ne' (measure_ne_top _ _)
  have hi : Ioo x y ⊆ Iio y \ Iio x := fun z hz => ⟨hz.2,not_lt.mpr hz.1.le⟩
  have ht := hp.trans_le (measureReal_mono hi)
  rw [measureReal_sdiff (Iio_subset_Iio h.le) measurableSet_Iio] at ht
  exact sub_pos.mp ht

theorem interior (x : ℝ) : 0 < distFn x ∧ distFn x < 1 :=
  ⟨lt_of_le_of_lt (measureReal_nonneg (μ := normal) (s := Iio (x-1)))
    (strict_cdf (sub_one_lt _)),(strict_cdf (lt_add_one x)).trans_le measureReal_le_one⟩

theorem quantile_exists (ht : 0 < t) (hu : t < 1) : ∃ x, distFn x = t := by
  obtain ⟨x,hx⟩ := (bot.eventually_le_const ht).exists
  obtain ⟨y,hy⟩ := (top.eventually_const_le hu).exists
  have hxy := strict_cdf.le_iff_le.mp (hx.trans hy)
  obtain ⟨z,_,he⟩ := intermediate_value_Icc hxy continuous_cdf.continuousOn ⟨hx,hy⟩
  exact ⟨z,he⟩

def quantile (t : ℝ) := if h : 0 < t ∧ t < 1 then (quantile_exists h.1 h.2).choose else 0

theorem quantile_ok (ht : 0 < t) (hu : t < 1) : distFn (quantile t) = t := by
  rw [quantile,dite_eq_left ⟨ht,hu⟩]
  exact (quantile_exists ht hu).choose_spec

theorem uniform (ht : 0 ≤ t) (hu : t ≤ 1) : normal.real {x | distFn x < t} = t := by
  rcases ht.eq_or_lt with rfl|ht
  · simp [not_lt.mpr (interior _).1.le]
  rcases hu.eq_or_lt with rfl|hu
  · simp [(interior _).2]
  have he : {x | distFn x < t} = Iio (quantile t) := by
    ext x
    rw [mem_ofPred,mem_Iio,← strict_cdf.lt_iff_lt (a := x) (b := quantile t),quantile_ok ht hu]
  rw [he];exact quantile_ok ht hu

end RegularCapacity.Bits
end

/-!
# A uniform finite label for the normal coordinate
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Bits

open MeasureTheory Filter Topology Set
open ProbabilityTheory Spectral Sampling Replacement Empirical Readout Obstruction Precision
open Smoothing (normal)
open scoped Real
variable {p q k n m : ℕ} {t u x y a b ε δ : ℝ}

def count (m : ℕ) : ℕ := 2^m
theorem count_pos (m : ℕ) : 0 < (count m:ℝ) := by unfold count;positivity

def tag (m : ℕ) (x : ℝ) : Fin (count m) :=
  ⟨⌊distFn x * (count m:ℝ)⌋₊, by
    have hn := count_pos m
    rw [Nat.floor_lt (mul_nonneg (interior x).1.le hn.le)]
    exact mul_lt_of_lt_one_left hn (interior x).2⟩

theorem tag_lt (m n : ℕ) : {x | (tag m x).val < n} = {x | distFn x < n/(count m:ℝ)} := by
  ext x
  simp only [mem_ofPred,tag,Nat.floor_lt (mul_nonneg (interior x).1.le (count_pos m).le),
    lt_div_iff₀ (count_pos m)]

theorem tag_meas (m : ℕ) : Measurable (tag m) := by
  have hm (n : ℕ) : MeasurableSet {x | (tag m x).val < n} := by
    rw [tag_lt];exact measurableSet_lt continuous_cdf.measurable measurable_const
  apply measurable_to_countable
  intro y
  convert (hm ((tag m y).val+1)).diff (hm (tag m y).val) using 1
  ext x
  simp only [mem_preimage,mem_singleton_iff,mem_ofPred,Set.mem_sdiff,Fin.ext_iff]
  omega

theorem tag_mass (j : Fin (count m)) : normal.real {x | tag m x = j} = 1/(count m:ℝ) := by
  have he : {x | tag m x = j} =
      {x | (tag m x).val < j.val+1} \ {x | (tag m x).val < j.val} := by
    ext x
    simp only [mem_ofPred,Set.mem_sdiff,Fin.ext_iff]
    omega
  have hb (n : ℕ) (hn : n ≤ count m) : normal.real {x | (tag m x).val < n} = n/(count m:ℝ) := by
    rw [tag_lt]
    exact uniform (by positivity) ((div_le_one (count_pos m)).mpr (by exact_mod_cast hn))
  have hs : {x | (tag m x).val < j.val} ⊆ {x | (tag m x).val < j.val+1} :=
    fun x hx => Nat.lt_succ_of_lt hx
  have hm : MeasurableSet {x | (tag m x).val < j.val} := by
    rw [tag_lt];exact measurableSet_lt continuous_cdf.measurable measurable_const
  rw [he,measureReal_sdiff hs hm,hb _ j.isLt,hb _ j.isLt.le,Nat.cast_succ]
  ring

end RegularCapacity.Bits
end

/-!
# Midpoint representatives converge pointwise along the quantile coupling
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Bits

open MeasureTheory Filter Topology Set
open ProbabilityTheory Spectral Sampling Replacement Empirical Readout Obstruction Precision
open Smoothing (normal)
open scoped Real
variable {p q k n m : ℕ} {t u x y a b ε δ : ℝ}

def mid (i : Fin (count m)) : ℝ := ((i.val:ℝ)+1/2)/(count m:ℝ)
def rep (i : Fin (count m)) : ℝ := quantile (mid i)

theorem rep_eq (i : Fin (count m)) : distFn (rep i) = mid i := by
  have hn := count_pos m
  refine quantile_ok (by unfold mid;positivity) ?_
  rw [mid,div_lt_one hn]
  have hv : (i.val:ℝ) + 1 ≤ count m := by exact_mod_cast i.isLt
  linarith

theorem mesh : Tendsto (fun m => 1/(count m:ℝ)) atTop (𝓝 0) := by
  apply tendsto_const_nhds.div_atTop
  simpa only [count,Nat.cast_pow,Nat.cast_ofNat] using!
    tendsto_pow_atTop_atTop_of_one_lt (show 1 < (2:ℝ) by norm_num)

theorem rep_limit (x : ℝ) : Tendsto (fun m => rep (tag m x)) atTop (𝓝 x) := by
  have ht : Tendsto (fun m => distFn (rep (tag m x))) atTop (𝓝 (distFn x)) := by
    have hl := (tendsto_const_nhds (x := distFn x)).sub mesh
    have hu := (tendsto_const_nhds (x := distFn x)).add mesh
    rw [sub_zero] at hl
    rw [add_zero] at hu
    have hb (m : ℕ) : distFn x - 1/(count m:ℝ) ≤ distFn (rep (tag m x)) ∧
        distFn (rep (tag m x)) ≤ distFn x + 1/(count m:ℝ) := by
      have hn := count_pos m
      rw [rep_eq,mid]
      have hr : ((tag m x).val:ℝ) ≤ distFn x * count m :=
        Nat.floor_le (mul_nonneg (interior _).1.le hn.le)
      have hs : distFn x * count m < ((tag m x).val:ℝ)+1 :=
        Nat.lt_floor_add_one _
      constructor <;> field_simp <;> linarith
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu (fun m => (hb m).1) (fun m => (hb m).2)
  apply tendsto_order.mpr
  constructor
  · intro y hy
    filter_upwards [ht.eventually (lt_mem_nhds (strict_cdf hy))] with m hm
    exact strict_cdf.lt_iff_lt.mp hm
  intro y hy
  filter_upwards [ht.eventually (gt_mem_nhds (strict_cdf hy))] with m hm
  exact strict_cdf.lt_iff_lt.mp hm

end RegularCapacity.Bits
end
