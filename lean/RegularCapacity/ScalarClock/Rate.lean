import RegularCapacity.ScalarClock.Secant
import RegularCapacity.Projection.Scalar
import RegularCapacity.Projection.Revealed

/-!
# Absolutely continuous scalar schedules including an initial flat interval
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.ScalarClock

open MeasureTheory Filter Topology Set
variable {p g : ℝ → ℝ} {t s a b : ℝ}

abbrev timeMeasure : Measure ℝ := volume.restrict (Ioc (0:ℝ) 1)

def velocity (g : ℝ → ℝ) (t : ℝ) := max (deriv g t) 0

theorem velocity_nonneg (g : ℝ → ℝ) (t : ℝ) : 0 ≤ velocity g t := le_max_right _ _

theorem measurable_velocity (g : ℝ → ℝ) : Measurable (velocity g) :=
  (measurable_deriv g).max measurable_const

theorem inside : ∀ᵐ t ∂timeMeasure, t ∈ Ioo (0:ℝ) 1 := by
  rw [timeMeasure,← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact ae_restrict_mem measurableSet_Ioo

theorem domain : ∀ᵐ t ∂timeMeasure, t ∈ Icc (0:ℝ) 1 :=
  inside.mono fun _ h => Ioo_subset_Icc_self h

structure Increasing (g : ℝ → ℝ) : Prop where
  continuous : AbsolutelyContinuousOnInterval g 0 1
  mono : MonotoneOn g (Icc 0 1)

structure Schedule (p : ℝ → ℝ) : Prop extends Increasing p where
  initial : 0 ≤ p 0
  finish : p 1 = 1

theorem velocity_eq (hg : MonotoneOn g (Icc 0 1)) (ht : t ∈ Ioo (0:ℝ) 1) :
    velocity g t = deriv g t := by
  have hh : 0 ≤ derivWithin g (Icc 0 1) t := hg.derivWithin_nonneg
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)] at hh
  exact max_eq_left hh

theorem Increasing.ae (h : Increasing g) :
    ∀ᵐ t ∂timeMeasure, HasDerivAt g (velocity g t) t := by
  have ha := h.continuous.ae_differentiableAt
  rw [uIcc_of_le zero_le_one] at ha
  filter_upwards [inside,ae_restrict_of_ae ha] with t ht hd
  rw [velocity_eq h.mono ht]
  exact (hd (Ioo_subset_Icc_self ht)).hasDerivAt

theorem Increasing.integrable (h : Increasing g) : Integrable (velocity g) timeMeasure := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    h.continuous.intervalIntegrable_deriv
  exact hi.congr (h.ae.mono fun _ he => he.deriv)

theorem Increasing.diff (h : Increasing g) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    g b - g a = ∫ u in Ioc a b, velocity g u := by
  have hac : AbsolutelyContinuousOnInterval g a b :=
    h.continuous.mono (by rw [uIcc_of_le hab,uIcc_of_le zero_le_one]; exact Icc_subset_Icc ha hb)
  rw [← hac.integral_deriv_eq_sub,intervalIntegral.integral_of_le hab]
  exact integral_congr_ae (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc ha hb) le_rfl)
    (h.ae.mono fun _ he => he.deriv))

theorem Increasing.cont (h : Increasing g) : ContinuousOn g (Icc 0 1) := by
  simpa only [uIcc_of_le zero_le_one] using h.continuous.continuousOn

theorem Schedule.range (h : Schedule p) (ht : t ∈ Icc (0:ℝ) 1) : p t ∈ Icc (0:ℝ) 1 :=
  ⟨h.initial.trans (h.mono (left_mem_Icc.mpr zero_le_one) ht ht.1),
    (h.mono ht (right_mem_Icc.mpr zero_le_one) ht.2).trans_eq h.finish⟩

theorem Schedule.reference (h : Schedule p) : Increasing (q p) :=
  ⟨LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval.mul h.continuous,
    fun _ hs _ ht hst => mul_le_mul hst (h.mono hs ht hst) (h.range hs).1 ht.1⟩

theorem Schedule.product (h : Schedule p) :
    ∀ᵐ t ∂timeMeasure, velocity (q p) t = p t + t * velocity p t := by
  filter_upwards [h.ae,h.reference.ae] with t h₁ h₂
  have he := h₂.unique ((hasDerivAt_id' t).mul h₁)
  simpa only [one_mul] using he

end RegularCapacity.ScalarClock
end

/-!
# The two measures and their pointwise cumulative functions
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.ScalarClock

open MeasureTheory Filter Topology Set
variable {p g : ℝ → ℝ} {t s a b : ℝ}

open Projection

def clamp (t : ℝ) := max 0 (min 1 t)

theorem clamp_mem (t : ℝ) : clamp t ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem clamp_eq (ht : t ∈ Icc (0:ℝ) 1) : clamp t = t := by
  rw [clamp,min_eq_right ht.2,max_eq_right ht.1]

theorem cumulative (h : Increasing g) (t : ℝ) :
    through timeMeasure (velocity g) t = g (clamp t)-g 0 := by
  rw [through,timeMeasure,Measure.restrict_restrict measurableSet_Iic,inter_comm,Ioc_inter_Iic]
  rcases le_total 0 (min 1 t) with hu|hu
  · rw [clamp,max_eq_right hu,← h.diff le_rfl hu (min_le_left _ _)]
  rw [Ioc_eq_empty_of_le hu,setIntegral_empty,clamp,max_eq_left hu,sub_self]

theorem cumulative_open (h : Increasing g) (t : ℝ) :
    before timeMeasure (velocity g) t = g (clamp t)-g 0 := by
  rw [before,Measure.restrict_congr_set Iio_ae_eq_Iic]
  exact cumulative h t

theorem Schedule.zero (h : Schedule p) :
    ∀ᵐ t ∂timeMeasure, p t = 0 → velocity p t = 0 ∧ velocity (q p) t = 0 := by
  filter_upwards [inside,h.product] with t ht hd
  intro he
  have hm : IsLocalMin p t := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with x hx
    exact he.trans_le (h.range hx).1
  have hv : velocity p t = 0 := by rw [velocity,hm.deriv_eq_zero,max_self]
  exact ⟨hv,by rw [hd,he,hv];ring⟩

def Schedule.clock (h : Schedule p) : Clock timeMeasure where
  p₀ := p 0
  P := velocity p
  Q := velocity (q p)
  t := clamp
  start := h.initial
  physical := velocity_nonneg _
  reference := velocity_nonneg _
  intP := h.integrable
  intQ := h.reference.integrable
  ends := by
    rw [timeMeasure,← h.diff le_rfl zero_le_one le_rfl,h.finish]
    ring
  total := by
    rw [timeMeasure,← h.reference.diff le_rfl zero_le_one le_rfl]
    simp [q,h.finish]
  time := measurable_const.max (measurable_const.min measurable_id)
  dominated := by
    intro x
    rw [cumulative h.reference]
    simp only [q,zero_mul,sub_zero]
    exact mul_le_of_le_one_right (clamp_mem x).1 (h.range (clamp_mem x)).2

theorem Schedule.p_eq (h : Schedule p) (t : ℝ) : h.clock.p t = p (clamp t) := by
  change p 0 + before timeMeasure (velocity p) t = _
  rw [cumulative_open h.toIncreasing];ring

theorem Schedule.q_eq (h : Schedule p) (t : ℝ) : h.clock.q t = q p (clamp t) := by
  change through timeMeasure (velocity (q p)) t = _
  rw [cumulative h.reference]
  simp [q]

theorem Schedule.stops (h : Schedule p) :
    ∀ᵐ t ∂timeMeasure, h.clock.p t = 0 → h.clock.Q t = 0 := by
  filter_upwards [domain,h.zero] with t ht hv
  rw [h.p_eq,clamp_eq ht]
  exact fun he => (hv he).2

theorem matched {B C : ℝ → ℝ} {Q : ℝ} (h : Data B C Q) (hp : Match B C p) :
    Schedule p :=
  ⟨⟨absolute h hp,monotone h hp⟩,(start h hp).ge,
    later h hp (right_mem_Icc.mpr h.cut.range.2)⟩

end RegularCapacity.ScalarClock
end

/-!
# Changing variables at possibly vanishing clock speed
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.ScalarClock

open MeasureTheory Filter Topology Set
variable {p g : ℝ → ℝ} {t s a b : ℝ}

open Projection

def Schedule.change (h : Schedule p) : TimeChange timeMeasure h.clock.q where
  U := 0
  V := 1
  start := 0
  T := velocity (q p)
  order := zero_le_one
  supported := domain
  initial := le_rfl
  nonneg := velocity_nonneg _
  measurable := measurable_velocity _
  integrable := h.reference.integrable
  cumulative := fun _ => (zero_add _).symm
  terminal := by rw [h.q_eq,clamp_eq (right_mem_Icc.mpr zero_le_one),q,h.finish,mul_one]

theorem Schedule.transform (h : Schedule p) :
    MeasurePreserving h.clock.q (timeMeasure.withDensity
      (fun t => ENNReal.ofReal (velocity (q p) t))) timeMeasure :=
  ⟨h.change.monotone.measurable,h.change.substitute⟩

theorem Schedule.transfer (h : Schedule p) {R : ℝ → Prop}
    (he : ∀ᵐ t ∂timeMeasure, R t) :
    ∀ᵐ t ∂timeMeasure, 0 < velocity (q p) t → R (q p t) := by
  have hu := h.transform.quasiMeasurePreserving.ae he
  rw [ae_withDensity_iff (measurable_velocity _).ennreal_ofReal] at hu
  filter_upwards [hu,domain] with t ht hm
  rw [h.q_eq,clamp_eq hm] at ht
  exact fun hv => ht (ENNReal.ofReal_pos.mpr hv).ne'

theorem Schedule.strict_on (h : Schedule p) (hpos : ∀ t ∈ Ioc (0:ℝ) 1, 0 < p t) :
    ∀ᵐ t ∂timeMeasure, 0 < velocity (q p) t := by
  filter_upwards [h.product,inside] with t he ht
  rw [he]
  exact add_pos_of_pos_of_nonneg (hpos t ⟨ht.1,ht.2.le⟩)
    (mul_nonneg ht.1.le (velocity_nonneg _ _))

theorem Schedule.ae_pull (h : Schedule p) (hpos : ∀ t ∈ Ioc (0:ℝ) 1, 0 < p t)
    {R : ℝ → Prop} (he : ∀ᵐ t ∂timeMeasure, R t) :
    ∀ᵐ t ∂timeMeasure, R (q p t) := by
  filter_upwards [h.transfer he,h.strict_on hpos] with t ht hv
  exact ht hv

theorem Schedule.substitute (h : Schedule p) (hg : Integrable g timeMeasure) :
    Integrable (fun t => velocity (q p) t * g (q p t)) timeMeasure ∧
    (∫ t, velocity (q p) t * g (q p t) ∂timeMeasure) = ∫ t, g t ∂timeMeasure := by
  have he : (fun t => h.change.T t * g (h.clock.q t)) =ᵐ[timeMeasure]
      fun t => velocity (q p) t * g (q p t) := by
    filter_upwards [domain] with t ht
    rw [h.q_eq,clamp_eq ht];rfl
  exact ⟨(h.change.pullback hg).congr he,(integral_congr_ae he.symm).trans (h.change.total_eq hg)⟩

end RegularCapacity.ScalarClock
end
