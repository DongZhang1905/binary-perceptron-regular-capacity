import RegularCapacity.Noise.Future

/-!
# A deterministic clock driven by an integrable density
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Warp

open MeasureTheory Filter Topology Set
open Projection (TimeChange)
open ScalarClock
open scoped InnerProductSpace
variable {r s t : ℝ} {p u v : ℝ → ℝ}

/-- The clock is constant off the unit interval. No lower bound on the
density is imposed, and the density need not be bounded above. -/
structure Clock where
  d : ℝ → ℝ
  nonneg : ∀ t, 0 ≤ d t
  measurable : Measurable d
  integrable : Integrable d timeMeasure
  total : (∫ t, d t ∂timeMeasure) = 1

namespace Clock

variable (C : Clock)

def time := Projection.through timeMeasure C.d

theorem finish : C.time 1 = 1 := by
  have he : Iic (1:ℝ) =ᵐ[timeMeasure] univ :=
    domain.mono fun t ht => iff_of_true ht.2 (mem_univ t)
  rw [time,Projection.through,setIntegral_congr_set he,setIntegral_univ,C.total]

def change : TimeChange timeMeasure C.time where
  U := 0
  V := 1
  start := 0
  T := C.d
  order := zero_le_one
  supported := domain
  initial := le_rfl
  nonneg := C.nonneg
  measurable := C.measurable
  integrable := C.integrable
  cumulative := fun _ => (zero_add _).symm
  terminal := C.finish

theorem start : C.time 0 = 0 := C.change.at_start

theorem monotone : Monotone C.time := C.change.monotone

theorem cont : ContinuousOn C.time (Icc 0 1) := C.change.continuous

theorem range (t : ℝ) : C.time t ∈ Icc (0:ℝ) 1 := by
  refine ⟨integral_nonneg C.nonneg,?_⟩
  exact (setIntegral_le_integral C.integrable (Eventually.of_forall C.nonneg)).trans_eq C.total

theorem onto (ht : t ∈ Icc (0:ℝ) 1) : ∃ s ∈ Icc (0:ℝ) 1, C.time s = t := by
  apply intermediate_value_Icc zero_le_one C.cont
  rwa [C.start,C.finish]

theorem map : MeasurePreserving C.time
    (timeMeasure.withDensity (fun t => ENNReal.ofReal (C.d t))) timeMeasure :=
  ⟨C.monotone.measurable,C.change.substitute⟩

theorem pull {R : ℝ → Prop} (h : ∀ᵐ r ∂timeMeasure, R r) :
    ∀ᵐ t ∂timeMeasure, 0 < C.d t → R (C.time t) := by
  have he := C.map.quasiMeasurePreserving.ae h
  rw [ae_withDensity_iff C.measurable.ennreal_ofReal] at he
  exact he.mono fun t ht hp => ht (ENNReal.ofReal_pos.mpr hp).ne'

theorem avoids (r : ℝ) : ∀ᵐ t ∂timeMeasure, 0 < C.d t → C.time t ≠ r := by
  refine C.pull (R := fun x => x ≠ r) ?_
  simp only [ae_iff,not_not]
  exact measure_singleton r

theorem sides (s : ℝ) :
    ∀ᵐ t ∂timeMeasure, 0 < C.d t → (C.time t ≤ C.time s ↔ t ≤ s) := by
  filter_upwards [C.avoids (C.time s)] with t ht
  intro hp
  exact ⟨fun h => le_of_not_gt fun hu =>
    ht hp (le_antisymm h (C.monotone hu.le)),fun h => C.monotone h⟩

theorem substitute (hu : Integrable u timeMeasure) :
    Integrable (fun t => C.d t * u (C.time t)) timeMeasure ∧
    (∫ t, C.d t * u (C.time t) ∂timeMeasure) = ∫ t, u t ∂timeMeasure :=
  ⟨C.change.pullback hu,C.change.total_eq hu⟩

theorem initial (hu : Integrable u timeMeasure) (s : ℝ) :
    (∫ t in Iic s, C.d t * u (C.time t) ∂timeMeasure) =
    ∫ r in Iic (C.time s), u r ∂timeMeasure := by
  rw [← integral_indicator measurableSet_Iic,← integral_indicator measurableSet_Iic,
    ← (C.substitute (hu.indicator measurableSet_Iic)).2]
  refine integral_congr_ae ?_
  filter_upwards [C.sides s] with t ht
  rcases (C.nonneg t).eq_or_lt with h|h
  · simp [Set.indicator,← h]
  by_cases he : t ≤ s <;> simp [Set.indicator,ht h,he]

end Clock

end RegularCapacity.Warp
end

/-!
# The scalar row clock in density form
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Warp

open MeasureTheory Filter Topology Set
open Projection (TimeChange)
open ScalarClock
open scoped InnerProductSpace
variable {r s t : ℝ} {p u v : ℝ → ℝ}

namespace Clock

def schedule (h : Schedule p) : Clock :=
  ⟨velocity (q p),velocity_nonneg _,measurable_velocity _,h.reference.integrable,h.clock.total⟩

theorem schedule_time (h : Schedule p) (ht : t ∈ Icc (0:ℝ) 1) :
    (schedule h).time t = q p t :=
  (h.q_eq _).trans (congrArg (q p) (clamp_eq ht))


end Clock

end RegularCapacity.Warp
end

/-!
# Pullback of deterministic white noise through a possibly stopped clock
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Warp

open MeasureTheory Filter Topology Set
open Projection (TimeChange)
open ScalarClock
open scoped InnerProductSpace
variable {r s t : ℝ} {p u v : ℝ → ℝ}
open Noise (Space Early head)
variable (C : Clock)

namespace Clock

def rescale (f : ℝ → ℝ) (t : ℝ) := √(C.d t) * f (C.time t)

theorem rescale_sq (f : ℝ → ℝ) (t : ℝ) :
    C.rescale f t ^ 2 = C.d t * f (C.time t) ^ 2 := by
  rw [rescale,mul_pow,Real.sq_sqrt (C.nonneg _)]

theorem rescale_mem (f : Space) : MemLp (C.rescale f) 2 timeMeasure := by
  have hm : Measurable (C.rescale f) :=
    C.measurable.sqrt.mul ((Lp.stronglyMeasurable f).measurable.comp C.monotone.measurable)
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  simp_rw [C.rescale_sq]
  exact (C.substitute (Lp.memLp f).integrable_sq).1

def pullback (f : Space) : Space := (C.rescale_mem f).toLp _

theorem pullback_ae (f : Space) :
    ⇑(C.pullback f) =ᵐ[timeMeasure] C.rescale f := MemLp.coeFn_toLp _

theorem pullback_inner (f g : Space) :
    ⟪C.pullback f,C.pullback g⟫_ℝ = ⟪f,g⟫_ℝ := by
  have hi : Integrable (fun t => f t * g t) timeMeasure :=
    (Lp.memLp f).integrable_mul (Lp.memLp g)
  rw [Response.pairing (C.pullback_ae f) (C.pullback_ae g),
    Response.pairing (D := f) (W := g) .rfl .rfl,← (C.substitute hi).2]
  exact integral_congr_ae (Eventually.of_forall fun t => by
    simp only [rescale]
    rw [mul_mul_mul_comm,Real.mul_self_sqrt (C.nonneg t)])

theorem pullback_add (f g : Space) :
    C.pullback (f+g) = C.pullback f + C.pullback g := by
  apply Lp.ext
  filter_upwards [C.pullback_ae (f+g),Lp.coeFn_add (C.pullback f) (C.pullback g),
    C.pullback_ae f,C.pullback_ae g,C.pull (Lp.coeFn_add f g)] with t hu hv hf hg hh
  rw [hu,hv,Pi.add_apply,hf,hg,rescale,rescale,rescale]
  rcases (C.nonneg t).eq_or_lt with h|h
  · simp [← h]
  rw [hh h,Pi.add_apply,mul_add]

theorem pullback_smul (a : ℝ) (f : Space) :
    C.pullback (a • f) = a • C.pullback f := by
  apply Lp.ext
  filter_upwards [C.pullback_ae (a • f),Lp.coeFn_smul a (C.pullback f),
    C.pullback_ae f,C.pull (Lp.coeFn_smul a f)] with t hu hv hf hh
  rw [hu,hv,Pi.smul_apply,hf,rescale,rescale]
  rcases (C.nonneg t).eq_or_lt with h|h
  · simp [← h]
  rw [hh h,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_left_comm]

def embed : Space →ₗᵢ[ℝ] Space where
  toFun := C.pullback
  map_add' := C.pullback_add
  map_smul' := C.pullback_smul
  norm_map' f := by
    have he := C.pullback_inner f f
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at he
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

theorem embed_ae (f : Space) :
    ⇑(C.embed f) =ᵐ[timeMeasure] C.rescale f := C.pullback_ae f

theorem embed_initial (f : Space) {s : ℝ} (hs : Early (C.time s) f) :
    Early s (C.embed f) := by
  filter_upwards [C.embed_ae f,C.sides s,C.pull hs] with t ht hd he
  intro hu
  rw [ht,rescale]
  rcases (C.nonneg t).eq_or_lt with h|h
  · simp [← h]
  rw [he h (lt_of_not_ge (mt (hd h).mp hu.not_ge)),mul_zero]

end Clock

end RegularCapacity.Warp
end
