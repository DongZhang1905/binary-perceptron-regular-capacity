import RegularCapacity.GaussianPath.RowProblem

/-!
# Moving compact tests for the weak row equation
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Action

open MeasureTheory Filter Topology Set
open GaussianPath LimitClock Columns
open scoped Real
variable {a B C R u v x y : ℝ} {p t : ℝ → ℝ} {D : RowData p} {P : Path}
variable {F : ℝ → Test} {W : ℝ → ℝ → ℝ}

def TimeSlope (F : ℝ → Test) (x : ℝ) (w : ℝ → ℝ) :=
  ∀ K : Set ℝ, IsCompact K → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ z in 𝓝[≠] x, ∀ y ∈ K, |((F z).f y - (F x).f y)/(z-x) - w y| ≤ ε

structure Moving (F : ℝ → Test) (W : ℝ → ℝ → ℝ) (u v C : ℝ) : Prop where
  nonneg : 0 ≤ C
  growth : ∀ x ∈ Icc u v, Growth (F x) C
  time : ∀ x ∈ Icc u v, ∀ z ∈ Icc u v, ∀ y,
    |(F z).f y-(F x).f y| ≤ C*|z-x|
  slope : ∀ᵐ x ∂volume.restrict (Ioc u v),
    TimeSlope F x (W x) ∧ Continuous (W x) ∧ ∀ y, |W x y| ≤ C

def movingMean (D : RowData p) (F : ℝ → Test) (n : ℕ) (x : ℝ) :=
  meanRow D (truncate (F x) n).f x

def truncTime (W : ℝ → ℝ → ℝ) (n : ℕ) (x : ℝ) (y : ℝ) := W x y * (mask n).f y

theorem truncTime_cont (n : ℕ) (hc : Continuous (W x)) : Continuous (truncTime W n x) :=
  hc.mul (mask n).cont

theorem truncTime_compact (n : ℕ) : HasCompactSupport (truncTime W n x) :=
  (mask_compact n).mul_left

theorem TimeSlope.truncated {w : ℝ → ℝ} (h : TimeSlope F x w) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in 𝓝[≠] x, ∀ y, |((truncate (F z) n).f y - (truncate (F x) n).f y)/(z-x) -
      w y * (mask n).f y| ≤ ε := by
  filter_upwards [h _ (mask_compact n) ε hε] with z hz
  intro y
  change |((F z).f y*(mask n).f y - (F x).f y*(mask n).f y)/(z-x)-_| ≤ _
  rw [← sub_mul,mul_div_right_comm,← sub_mul,abs_mul]
  by_cases hy : (mask n).f y = 0
  · simp [hy,hε.le]
  have hm : y ∈ tsupport (mask n).f := subset_closure hy
  exact (mul_le_of_le_one_right (abs_nonneg _) (mask_small _ _)).trans (hz y hm)

theorem Moving.lip (h : Moving F W u v C) (he : Evolution a p t D P B)
    (hu : 0 ≤ u) (hv : v ≤ 2) (hr : MaskBound R) (n : ℕ) :
    LipschitzOnWith ⟨C+(C+3*(C*R))*B,by
      have hc := h.nonneg
      have hp := he.nonneg
      have hh := hr.1
      positivity⟩ (movingMean D F n) (Icc u v) := by
  refine LipschitzOnWith.of_dist_le_mul fun z hz x hx => ?_
  let g := truncate (F z) n
  let f := truncate (F x) n
  have hd (y) : |g.f y-f.f y| ≤ C*|z-x| := by
    change |(F z).f y*(mask n).f y-(F x).f y*(mask n).f y| ≤ _
    rw [← sub_mul,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (mask_small _ _)).trans (h.time x hx z hz y)
  have hh := mean_perturb (D.ν z) g.cont f.cont g.compact f.compact hd
  have hl := he.time f (fun y => ((h.growth x hx).truncate hr n y).1)
    (fun y => ((h.growth x hx).truncate hr n y).2)
    x (Icc_subset_Icc hu hv hx) z (Icc_subset_Icc hu hv hz)
  refine (dist_triangle _ (meanRow D f.f z) _).trans ?_
  rw [Real.dist_eq,Real.dist_eq,Real.dist_eq]
  exact (add_le_add hh hl).trans (le_of_eq (add_mul _ _ _).symm)

end RegularCapacity.Action
end

/-!
# Differentiating a time-dependent test against a weak solution
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Action

open MeasureTheory Filter Topology Set
open GaussianPath LimitClock Columns
open scoped Real
variable {a B C R u v x y : ℝ} {p t : ℝ → ℝ} {D : RowData p} {P : Path}
variable {F : ℝ → Test} {W : ℝ → ℝ → ℝ}

def flowSlope (D : RowData p) (F : ℝ → Test) (n : ℕ) (x z : ℝ) :=
  (meanRow D (truncate (F z) n).f z-meanRow D (truncate (F x) n).f z)/(z-x)

theorem slope_read (he : Evolution a p t D P B)
    (hx : x ∈ Ioo (0:ℝ) 2) (hs : TimeSlope F x (W x)) (hc : Continuous (W x)) (n : ℕ) :
    Tendsto (flowSlope D F n x) (𝓝[≠] x) (𝓝 (meanRow D (truncTime W n x) x)) := by
  have ht := (he.test _ (truncTime_cont n hc) (truncTime_compact n)).continuousAt
    (Icc_mem_nhds hx.1 hx.2)
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [hs.truncated n (half_pos hε),
    (ht.tendsto.mono_left nhdsWithin_le_nhds).eventually (Metric.ball_mem_nhds _ (half_pos hε))]
    with z hz he'
  refine (dist_triangle _ (meanRow D (truncTime W n x) z) _).trans_lt
    ((add_lt_add_of_le_of_lt ?_ (Metric.mem_ball.1 he')).trans_eq (add_halves _))
  let g := truncate (F z) n
  let f := truncate (F x) n
  have hg := g.cont.integrable_of_hasCompactSupport (μ := D.ν z) g.compact
  have hf := f.cont.integrable_of_hasCompactSupport (μ := D.ν z) f.compact
  have hd : HasCompactSupport (fun y => (g.f y-f.f y)/(z-x)) :=
    (g.compact.sub f.compact).comp_left (g := fun y => y/(z-x)) (by simp)
  rw [Real.dist_eq]
  have hh := mean_perturb (D.ν z) ((g.cont.sub f.cont).div_const (z-x))
    (truncTime_cont n hc) hd (truncTime_compact n) hz
  simp only [integral_div,Pi.sub_apply,integral_sub hg hf] at hh
  exact hh

theorem moving_derivative (he : Evolution a p t D P B) (hx : x ∈ Ioo (0:ℝ) 2)
    (hd : ∀ T : RowTest, HasDerivAt (meanRow D T.f) (rowGenerator D T x) x)
    (hs : TimeSlope F x (W x)) (hc : Continuous (W x)) (n : ℕ) :
    HasDerivAt (movingMean D F n)
      (meanRow D (truncTime W n x) x + rowGenerator D (truncate (F x) n) x) x := by
  apply hasDerivAt_iff_tendsto_slope.2
  refine ((slope_read he hx hs hc n).add (hd (truncate (F x) n)).tendsto_slope).congr fun z => ?_
  simp only [flowSlope,movingMean,slope_def_field,← add_div,sub_add_sub_cancel]

theorem interiors : ∀ᵐ x ∂volume.restrict (Ioc u v), x ∈ Ioo u v := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    (show ∀ᵐ x ∂volume.restrict (Ioc u v), x ≠ v from by rw [ae_iff]; simp)] with x hx hn
  exact ⟨hx.1,hx.2.lt_of_ne hn⟩

theorem Moving.derivative (h : Moving F W u v C) (he : Evolution a p t D P B)
    (hu : 0 ≤ u) (hv : v ≤ 2) :
    ∀ᵐ x ∂volume.restrict (Ioc u v), ∀ n,
      deriv (movingMean D F n) x = meanRow D (truncTime W n x) x +
        rowGenerator D (truncate (F x) n) x := by
  have hm : volume.restrict (Ioc u v) ≤ window := Measure.restrict_mono (Ioc_subset_Ioc hu hv) le_rfl
  filter_upwards [h.slope,interiors,ae_mono hm he.equation] with x hs hx hd
  exact fun n => (moving_derivative he (Ioo_subset_Ioo hu hv hx) hd hs.1 hs.2.1 n).deriv

end RegularCapacity.Action
end

/-!
# Limits of the truncated values and their generators
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Action

open MeasureTheory Filter Topology Set
open GaussianPath LimitClock Columns
open scoped Real
variable {a B C R u v x y : ℝ} {p t : ℝ → ℝ} {D : RowData p} {P : Path}
variable {F : ℝ → Test} {W : ℝ → ℝ → ℝ}

variable {T : Test}

theorem linear_int (he : Evolution a p t D P B) (C x : ℝ) :
    Integrable (fun y => C*(1+|y|)) (D.ν x) :=
  ((integrable_const 1).add ((he.moment x).1.integrable (by norm_num)).abs).const_mul C

theorem growth_int (he : Evolution a p t D P B) (hT : Growth T C) (x : ℝ) :
    Integrable T.f (D.ν x) :=
  (linear_int he C x).mono' T.cont.measurable.aestronglyMeasurable
    (.of_forall fun y => by rw [Real.norm_eq_abs]; exact hT.value y)

theorem moving_mean_limit (he : Evolution a p t D P B) (hF : Growth (F x) C) :
    Tendsto (fun n => movingMean D F n x) atTop (𝓝 (meanRow D (F x).f x)) := by
  refine tendsto_integral_of_dominated_convergence (μ := D.ν x)
    (F := fun n => (truncate (F x) n).f) _ (fun n =>
      (truncate (F x) n).cont.measurable.aestronglyMeasurable)
    (linear_int he C x) (fun n => .of_forall fun y => ?_) (.of_forall fun y => ?_)
  · rw [Real.norm_eq_abs]
    change |(F x).f y * (mask n).f y| ≤ _
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (mask_small _ _)).trans (hF.value y)
  · exact EventuallyEq.tendsto ((trunc_exact _ y).mono fun _ h => h.1)

def generator (D : RowData p) (F : ℝ → Test) (W : ℝ → ℝ → ℝ) (x : ℝ) :=
  meanRow D (W x) x + ((∫ y, (F x).d y*D.g x y ∂D.ν x) +
    (∫ y, (F x).dd y ∂D.variance x)/2)

theorem time_limit (D : RowData p) (x : ℝ) (hc : Continuous (W x)) (hw : ∀ y, |W x y| ≤ C) :
    Tendsto (fun n => meanRow D (truncTime W n x) x) atTop (𝓝 (meanRow D (W x) x)) := by
  refine tendsto_integral_of_dominated_convergence (μ := D.ν x) (F := fun n => truncTime W n x)
    (fun _ => C) (fun n => (truncTime_cont n hc).measurable.aestronglyMeasurable)
    (integrable_const _) (fun n => .of_forall fun y => ?_) (.of_forall fun y => ?_)
  · rw [Real.norm_eq_abs,truncTime,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (mask_small _ _)).trans (hw y)
  · exact EventuallyEq.tendsto ((mask_one y).mono fun n hn => by
      simp only [truncTime,hn.self_of_nhds,mul_one])

theorem drift_limit (D : RowData p) (x : ℝ) (hg : Growth T C) (hr : MaskBound R) :
    Tendsto (fun n => ∫ y, (truncate T n).d y * D.g x y ∂D.ν x)
      atTop (𝓝 (∫ y, T.d y * D.g x y ∂D.ν x)) := by
  have hi : Integrable (D.g x) (D.ν x) := (D.drift x).integrable (by norm_num)
  refine tendsto_integral_of_dominated_convergence
    (fun y => (C+3*(C*R))*|D.g x y|) (fun n =>
      (((Ito.slope_cont (truncate T n).toTest).measurable).mul
        (D.measurable x)).aestronglyMeasurable)
    (hi.abs.const_mul _) (fun n => .of_forall fun y => ?_) (.of_forall fun y => ?_)
  · rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_right (hg.truncate hr n y).1 (abs_nonneg _)
  · exact EventuallyEq.tendsto ((trunc_exact T y).mono fun _ h => by simp only [h.2.1])

theorem variance_limit (D : RowData p) (x : ℝ) (hg : Growth T C) (hr : MaskBound R) :
    Tendsto (fun n => ∫ y, (truncate T n).dd y ∂D.variance x)
      atTop (𝓝 (∫ y, T.dd y ∂D.variance x)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => C+3*(C*R)) (fun n =>
    (truncate T n).continuous.measurable.aestronglyMeasurable)
    (integrable_const _) (fun n => .of_forall fun y => ?_) (.of_forall fun y => ?_)
  · rw [Real.norm_eq_abs]
    exact (hg.truncate hr n y).2
  · exact EventuallyEq.tendsto ((trunc_exact _ y).mono fun _ h => h.2.2)

end RegularCapacity.Action
end

/-!
# An integrated chain rule for moving tests with at most linear growth
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Action

open MeasureTheory Filter Topology Set
open GaussianPath LimitClock Columns
open scoped Real
variable {a B C R u v x y : ℝ} {p t : ℝ → ℝ} {D : RowData p} {P : Path}
variable {F : ℝ → Test} {W : ℝ → ℝ → ℝ}

theorem Moving.chain (h : Moving F W u v C) (he : Evolution a p t D P B)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 2) :
    IntegrableOn (generator D F W) (Ioc u v) ∧
    (∫ x in Ioc u v, generator D F W x) =
      meanRow D (F v).f v - meanRow D (F u).f u := by
  obtain ⟨R,hr⟩ := mask_bound
  let H := fun n => deriv (movingMean D F n)
  let M := C+(C+3*(C*R))*B
  let μ := volume.restrict (Ioc u v)
  have hs (n) : AEStronglyMeasurable (H n) μ :=
    (measurable_deriv _).aestronglyMeasurable
  have hb : ∀ᵐ x ∂μ, ∀ n, ‖H n x‖ ≤ M := by
    filter_upwards [interiors] with x hx
    intro n
    exact norm_deriv_le_of_lipschitzOn (Icc_mem_nhds hx.1 hx.2) (h.lip he hu hv hr n)
  have hl : ∀ᵐ x ∂μ, Tendsto (fun n => H n x) atTop (𝓝 (generator D F W x)) := by
    filter_upwards [h.derivative he hu hv,h.slope,ae_restrict_mem measurableSet_Ioc]
      with x hd hw hx
    have hg := h.growth x (Ioc_subset_Icc_self hx)
    have ht := time_limit D x hw.2.1 hw.2.2
    have hi := (drift_limit D x hg hr).add ((variance_limit D x hg hr).div_const 2)
    exact (ht.add hi).congr fun n => (hd n).symm
  have hi : Integrable (fun _ => M) μ := integrable_const _
  refine ⟨hi.mono' (aestronglyMeasurable_of_tendsto_ae atTop hs hl) ?_,?_⟩
  · filter_upwards [hb,hl] with x h₁ h₂
    exact le_of_tendsto h₂.norm (.of_forall h₁)
  have ht := tendsto_integral_of_dominated_convergence _ hs hi
    (fun n => hb.mono fun _ hx => hx n) hl
  have heq (n) : (∫ x, H n x ∂μ) = movingMean D F n v-movingMean D F n u := by
    have hb' := h.lip he hu hv hr n
    rw [← uIcc_of_le huv] at hb'
    exact (intervalIntegral.integral_of_le huv).symm.trans
      hb'.absolutelyContinuousOnInterval.integral_deriv_eq_sub
  have h₁ := moving_mean_limit he (h.growth _ (right_mem_Icc.mpr huv))
  have h₂ := moving_mean_limit he (h.growth _ (left_mem_Icc.mpr huv))
  exact tendsto_nhds_unique (ht.congr heq) (h₁.sub h₂)

end RegularCapacity.Action
end
