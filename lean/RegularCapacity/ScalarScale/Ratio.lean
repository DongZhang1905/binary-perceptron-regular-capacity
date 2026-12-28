import RegularCapacity.ScalarScale.Change

/-!
# Matching a lower available mean column speed
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.ScalarScale

open MeasureTheory Filter Topology Set
open ProbabilityTheory Projection
open Stochastic (Integrand)
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : NNReal → Ω → ℝ} (H : IsPreBrownianReal W μ)
  {P : Columns.Path} {x Q t : ℝ} {f : Integrand H} {p : ℝ → ℝ}
open ScalarClock
open Stochastic (ito integralAt)
open scoped InnerProductSpace
open MathFin.FilteredIto.CommonPredictable
variable {g : Integrand H} {s : ℝ}
variable {b : ℝ → Lp ℝ 2 μ} {a : ℝ} {u : ℝ → ℝ}
open ScalarRow
variable {w : Weight}
variable {v : Weight}

def ratio (u : ℝ → ℝ) (hu : Measurable u) (v : Weight) : Weight where
  val t := ScalarClock.clamp (v.val t / u t)
  measurable := measurable_const.max (measurable_const.min (v.measurable.div hu))
  bounds _ := clamp_mem _

def loss (u : ℝ → ℝ) (v : Weight) (t : ℝ) := (max (u t - v.val t) 0)^2

theorem ratio_eq (hu : Measurable u) (v : Weight) (ht : 0 ≤ u t) :
    (ratio u hu v).val t * u t = min (u t) (v.val t) := by
  rcases ht.eq_or_lt with hz|hz
  · rw [← hz,mul_zero,min_eq_left (v.bounds _).1]
  change max 0 (min 1 (v.val t / u t)) * u t = _
  rw [max_eq_right (le_min zero_le_one (div_nonneg (v.bounds _).1 hz.le)) ]
  rcases le_total (v.val t) (u t) with hv|hv
  · rw [min_eq_right hv,min_eq_right ((div_le_one hz).mpr hv),div_mul_cancel₀ _ hz.ne']
  rw [min_eq_left hv,min_eq_left ((one_le_div hz).mpr hv),one_mul]

theorem cost_split (hu : Measurable u) (v : Weight) (ht : 0 ≤ u t) :
    (ratio u hu v).val t ^ 2 * u t ^ 2 ≤ v.val t ^ 2 ∧
    (1 - (ratio u hu v).val t) ^ 2 * u t ^ 2 = loss u v t := by
  rw [← mul_pow,← mul_pow,sub_mul,one_mul,ratio_eq hu v ht]
  constructor
  · exact pow_le_pow_left₀ (le_min ht (v.bounds _).1) (min_le_right _ _) _
  rw [loss]
  rcases le_total (u t) (v.val t) with hv|hv
  · rw [min_eq_left hv,max_eq_right (sub_nonpos.mpr hv),sub_self]
  rw [min_eq_right hv,max_eq_left (sub_nonneg.mpr hv)]

theorem loss_int (P : Columns.Path) (v : Weight) :
    Integrable (loss P.h v) timeMeasure := by
  apply (P.integrable_sq 0 1).mono'
    (((P.measurable_h.sub v.measurable).max measurable_const).pow_const 2).aestronglyMeasurable
  apply Eventually.of_forall
  intro t
  change ‖(max (P.h t - v.val t) 0)^2‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le (sub_le_self _ (v.bounds _).1)
    (P.range _).1) _

end RegularCapacity.ScalarScale
end

/-!
# Deficit estimates under one-sided approximation of column speeds
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.ScalarScale

open MeasureTheory Filter Topology Set
open ProbabilityTheory Projection
open Stochastic (Integrand)
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : NNReal → Ω → ℝ} (H : IsPreBrownianReal W μ)
  {P : Columns.Path} {x Q t : ℝ} {f : Integrand H} {p : ℝ → ℝ}
open ScalarClock
open Stochastic (ito integralAt)
open scoped InnerProductSpace
open MathFin.FilteredIto.CommonPredictable
variable {g : Integrand H} {s : ℝ}
variable {b : ℝ → Lp ℝ 2 μ} {a : ℝ} {u : ℝ → ℝ}
open ScalarRow
variable {w : Weight}
variable {v : Weight}

variable {H}

theorem margin (ha : 0 < a) (h : Control H p b g)
    (hc : ∀ᵐ t ∂timeMeasure, a * charge H p b g t ≤ P.h t ^ 2)
    (ht : ∀ᵐ ω ∂μ, 0 ≤ (Positive.endpoint H + offset H p b g) ω)
    (v : Weight) :
    ∃ (b' : ℝ → Lp ℝ 2 μ) (g' : Integrand H),
      Control H p b' g' ∧
      (∀ᵐ t ∂timeMeasure, a * charge H p b' g' t ≤ v.val t ^ 2) ∧
      a * deficit (Positive.endpoint H + offset H p b' g') ^ 2 ≤
        ∫ t, loss P.h v t ∂timeMeasure := by
  let w := ratio P.h P.measurable_h v
  let b' := scale w b
  let g' := multiply H (lift h.clock w) g
  refine ⟨b',g',control h w,?_,?_⟩
  · filter_upwards [hc,cost h.clock b g w] with t h₁ h₂
    unfold b' g'
    rw [h₂,mul_left_comm]
    exact (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)).trans
      (cost_split P.measurable_h v (P.range t).1).1
  have he := distance h w ha (loss_int P v) (by
    filter_upwards [hc] with t h₁
    exact (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)).trans_eq
      (cost_split P.measurable_h v (P.range t).1).2)
  have hd : deficit (Positive.endpoint H + offset H p b g) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ht] with ω hω
    exact max_eq_left (neg_nonpos.mpr hω)
  have hu := deficit_shift (Positive.endpoint H + offset H p b g)
    (offset H p b g - offset H p b' g')
  rw [hd,zero_add,add_sub_assoc,sub_sub_cancel] at hu
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (deficit_nonneg _) hu 2) ha.le).trans he

theorem approximate (H : IsPreBrownianReal W μ) (ha : 0 < a) (ha' : a ≤ Canonical.value) :
    ∃ P : Columns.Path, Columns.Full P ∧ ∃ p : ℝ → ℝ, Inverse p ∧
      ∀ v : Weight, ∃ (b : ℝ → Lp ℝ 2 μ) (g : Integrand H), Control H p b g ∧
        (∀ᵐ t ∂timeMeasure, a * charge H p b g t ≤ v.val t ^ 2) ∧
        a * deficit (Positive.endpoint H + offset H p b g) ^ 2 ≤
          ∫ t, loss P.h v t ∂timeMeasure := by
  obtain ⟨P,p,b,g,hp,hc,_,he,ht⟩ := ScalarTest.sufficient H ha'
  exact ⟨P,hp,p,hc.clock,margin ha hc he ht⟩

end RegularCapacity.ScalarScale
end
