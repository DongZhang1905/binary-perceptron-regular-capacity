import RegularCapacity.ScalarTest.Closure

/-!
# Scaling a drift and a stochastic correction by the same clock ratio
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

def complement (w : Weight) : Weight where
  val t := 1 - w.val t
  measurable := measurable_const.sub w.measurable
  bounds t := ⟨sub_nonneg.mpr (w.bounds t).2,sub_le_self _ (w.bounds t).1⟩

def lift (h : Inverse p) (w : Weight) : Weight where
  val r := w.val (h.time r)
  measurable := w.measurable.comp h.monotone.measurable
  bounds r := w.bounds (h.time r)

def scale (w : Weight) (b : ℝ → Lp ℝ 2 μ) (t : ℝ) := w.val t • b t

omit [IsProbabilityMeasure μ] in
theorem integrable {b : ℝ → Lp ℝ 2 μ} (hi : Integrable b timeMeasure) (w : Weight) :
    Integrable (fun t => w.val t • b t) timeMeasure := by
  refine hi.norm.mono' (w.measurable.aestronglyMeasurable.smul hi.aestronglyMeasurable)
    (Eventually.of_forall ?_)
  intro t
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (w.bounds t).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (w.bounds t).2

variable {H}

omit [IsProbabilityMeasure μ] in
theorem adapted (h : ScalarTest.Adapted H p b) (w : Weight) :
    ScalarTest.Adapted H p (scale w b) := by
  refine ⟨h.clock,h.history.mono (fun _ ht => Submodule.smul_mem _ _ ht),?_⟩
  refine (integrable h.integrable w).congr (Eventually.of_forall ?_)
  intro t
  exact smul_comm _ _ _

omit [IsProbabilityMeasure μ] in
theorem measurable (hm : AEStronglyMeasurable b timeMeasure) (w : Weight) :
    AEStronglyMeasurable (scale w b) timeMeasure :=
  w.measurable.aestronglyMeasurable.smul hm

omit [IsProbabilityMeasure μ] in
theorem control (h : Control H p b g) (w : Weight) :
    Control H p (scale w b) (multiply H (lift h.clock w) g) := by
  have hs := adapted (ScalarTest.adapted h) w
  refine ⟨h.clock,measurable h.measurable w,hs.history,hs.integrable,?_⟩
  filter_upwards [h.nonneg,multiply_ae H (lift h.clock w) g] with z hz he
  rw [he]
  have hb := (lift h.clock w).bounds z.1
  linarith only [hb.2,mul_nonneg hb.1 hz]

theorem cost (h : Inverse p) (b : ℝ → Lp ℝ 2 μ) (g : Integrand H) (w : Weight) :
    ∀ᵐ t ∂timeMeasure, charge H p (scale w b) (multiply H (lift h w) g) t =
      w.val t ^ 2 * charge H p b g t := by
  filter_upwards [domain,h.transfer (density H (lift h w) g)] with t ht he
  rw [ScalarRow.charge,ScalarRow.charge,scale,norm_smul,Real.norm_eq_abs,abs_of_nonneg (w.bounds t).1,mul_pow]
  rcases (velocity_nonneg (q p) t).eq_or_lt with hz|hz
  · simp [← hz]
  rw [he hz,show (lift h w).val (q p t) = w.val t from congrArg w.val (h.left ht)]
  ring

end RegularCapacity.ScalarScale
end

/-!
# Complementary controls add back to the original terminal value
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

omit [IsProbabilityMeasure μ] in
theorem volatility (h : Inverse p) (g : Integrand H) (w : Weight) :
    multiply H (lift h w) g + multiply H (lift h (complement w)) g = g := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (multiply H (lift h w) g) (multiply H (lift h (complement w)) g),
    multiply_ae H (lift h w) g,multiply_ae H (lift h (complement w)) g] with z he hx hy
  rw [he,Pi.add_apply,hx,hy]
  simp only [lift,complement]
  ring

variable {H}

theorem split (h : Control H p b g) (w : Weight) :
    offset H p (scale w b) (multiply H (lift h.clock w) g) +
      offset H p (scale (complement w) b) (multiply H (lift h.clock (complement w)) g) =
      offset H p b g := by
  unfold offset
  rw [add_add_add_comm,← map_add,volatility,← integral_add (control h w).integrable
    (control h (complement w)).integrable]
  refine congrArg (· + _) (integral_congr_ae (Eventually.of_forall ?_))
  intro t
  simp only [scale,complement,← smul_add,← add_smul,add_sub_cancel,one_smul]

theorem deficit_shift (Y D : Lp ℝ 2 μ) :
    deficit (Y-D) ≤ deficit Y + ‖D‖ := by
  have hu := Endpoint.mean_abs_le (Lp.memLp D)
  rw [← Projection.norm_sq,Real.sqrt_sq (norm_nonneg _)] at hu
  exact (Projection.shift_deficit Y D).trans (add_le_add le_rfl hu)

theorem distance (h : Control H p b g) (w : Weight)
    (ha : 0 < a) (hi : Integrable u timeMeasure)
    (he : ∀ᵐ t ∂timeMeasure, (1 - w.val t)^2 * (a * charge H p b g t) ≤ u t) :
    a * ‖offset H p b g - offset H p (scale w b) (multiply H (lift h.clock w) g)‖ ^ 2 ≤
      ∫ t, u t ∂timeMeasure := by
  have hs := control h (complement w)
  have hd : offset H p b g - offset H p (scale w b) (multiply H (lift h.clock w) g) =
      offset H p (scale (complement w) b) (multiply H (lift h.clock (complement w)) g) :=
    sub_eq_of_eq_add (by rw [add_comm,split h w])
  rw [hd]
  refine ((ScalarTest.adapted hs).within hs.measurable ha hi ?_).1
  filter_upwards [he,cost h.clock b g (complement w)] with t ht hc
  rw [hc,mul_left_comm]
  exact ht

end RegularCapacity.ScalarScale
end
