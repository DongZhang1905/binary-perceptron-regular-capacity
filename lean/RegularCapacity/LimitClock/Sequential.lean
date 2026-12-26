import RegularCapacity.GaussianPath.ClockEvents

/-!
# Pointwise subsequences of bounded Lipschitz functions on the entire real line
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.LimitClock

open MeasureTheory Filter Topology Set
open TopologicalSpace
variable {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {C : NNReal} {A B : ℝ}

theorem seq_lip (h : ∀ n, LipschitzWith C (f n))
    (hs : ∀ n t, f n t ∈ Icc A B) :
    ∃ (r : ℕ → ℕ) (g : ℝ → ℝ), StrictMono r ∧
      ∀ t, Tendsto (fun n => f (r n) t) atTop (𝓝 (g t)) := by
  obtain ⟨d,hd⟩ := exists_dense_seq ℝ
  let X : ℕ → ℕ → Icc A B := fun n j => ⟨f n (d j),hs n (d j)⟩
  obtain ⟨z,r,hr,hz⟩ := CompactSpace.tendsto_subseq X
  have hn (t : ℝ) : CauchySeq (fun n => f (r n) t) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hd' : 0 < ε/(3*((C:ℝ)+1)) := by positivity
    obtain ⟨j,hj⟩ := hd.exists_dist_lt t hd'
    have hc (n) : dist (f (r n) t) (f (r n) (d j)) < ε/3 := by
      apply lt_of_le_of_lt ((h (r n)).dist_le_mul t (d j))
      have hu := (lt_div_iff₀ (by positivity : (0:ℝ) < 3*((C:ℝ)+1))).mp hj
      linarith only [hu,dist_nonneg (x := t) (y := d j)]
    have hv : Tendsto (fun n => f (r n) (d j)) atTop (𝓝 (z j).val) :=
      (continuous_subtype_val.tendsto (z j)).comp (tendsto_pi_nhds.mp hz j)
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hv.cauchySeq (ε/3) (by positivity)
    refine ⟨N,fun i hi k hk => ?_⟩
    have hh := hN i hi k hk
    exact (dist_triangle4 _ (f (r i) (d j)) (f (r k) (d j)) _).trans_lt
      (by rw [dist_comm (f (r k) (d j)) (f (r k) t)]
          linarith only [hc i,hc k,hh])
  choose y hy using fun t => cauchySeq_tendsto_of_complete (hn t)
  exact ⟨r,y,hr,hy⟩

theorem limit_lip (h : ∀ n, LipschitzWith C (f n))
    (hv : ∀ t, Tendsto (fun n => f n t) atTop (𝓝 (g t))) :
    LipschitzWith C g := by
  refine LipschitzWith.of_dist_le_mul fun x y =>
    le_of_tendsto ((hv x).dist (hv y)) (.of_forall fun n => (h n).dist_le_mul x y)

theorem limit_mono (h : ∀ n, Monotone (f n))
    (hv : ∀ t, Tendsto (fun n => f n t) atTop (𝓝 (g t))) :
    Monotone g := fun x y he =>
  le_of_tendsto_of_tendsto (hv x) (hv y) (.of_forall fun n => h n he)

theorem limit_range (h : ∀ n t, f n t ∈ Icc A B)
    (hv : ∀ t, Tendsto (fun n => f n t) atTop (𝓝 (g t))) (t : ℝ) :
    g t ∈ Icc A B :=
  isClosed_Icc.mem_of_tendsto (hv t) (.of_forall fun n => h n t)

end RegularCapacity.LimitClock
end

/-!
# An atomless parametrization on a fixed window, including both plateaus
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.LimitClock

open MeasureTheory Filter Topology Set
open Projection
variable {f : ℝ → ℝ} {C : NNReal}

abbrev window : Measure ℝ := volume.restrict (Ioc (0:ℝ) 2)

theorem window_support : ∀ᵐ x ∂window, x ∈ Icc (0:ℝ) 2 :=
  (ae_restrict_mem measurableSet_Ioc).mono fun _ hx => ⟨hx.1.le,hx.2⟩

theorem slope_int (hf : LipschitzWith C f) : Integrable (deriv f) window :=
  Integrable.of_bound (measurable_deriv f).aestronglyMeasurable (C:ℝ)
    (.of_forall fun _ => norm_deriv_le_of_lipschitz hf)

theorem primitive (hf : LipschitzWith C f) {x : ℝ} (h : 0 ≤ x) :
    (∫ y in Ioc 0 x, deriv f y) = f x-f 0 := by
  rw [← intervalIntegral.integral_of_le h]
  exact hf.lipschitzOnWith.absolutelyContinuousOnInterval.integral_deriv_eq_sub

theorem slope_total (hf : LipschitzWith C f) :
    (∫ y, deriv f y ∂window) = f 2-f 0 := primitive hf (by norm_num)

theorem cumulative (hf : LipschitzWith C f) (hl : ∀ x, x ≤ 0 → f x = f 0)
    (hr : ∀ x, 2 ≤ x → f x = f 2) (x : ℝ) :
    f x = f 0 + through window (deriv f) x := by
  unfold through window
  rw [Measure.restrict_restrict measurableSet_Iic]
  rcases le_total x 0 with h|h
  · have he : Iic x ∩ Ioc (0:ℝ) 2 = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ha => (ha.2.1.trans_le (ha.1.trans h)).false
    rw [he,setIntegral_empty,add_zero,hl x h]
  rcases le_total 2 x with g|g
  · have he : Iic x ∩ Ioc (0:ℝ) 2 = Ioc (0:ℝ) 2 :=
      inter_eq_self_of_subset_right fun _ hy => hy.2.trans g
    rw [he,primitive hf (by norm_num),hr x g,add_sub_cancel]
  · have he : Iic x ∩ Ioc (0:ℝ) 2 = Ioc 0 x := by
      ext y
      exact ⟨fun hy => ⟨hy.2.1,hy.1⟩,fun hy => ⟨hy.2,hy.1,hy.2.trans g⟩⟩
    rw [he,primitive hf h,add_sub_cancel]

end RegularCapacity.LimitClock
end

/-!
# Construction of the column change of variables and the row reference clock
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.LimitClock

open MeasureTheory Filter Topology Set
open Projection
variable {f : ℝ → ℝ}

structure Shape (f : ℝ → ℝ) : Prop where
  mono : Monotone f
  lip : LipschitzWith 1 f
  mem : ∀ x, f x ∈ Icc 0 1
  left : ∀ x, x ≤ 0 → f x = f 0
  endval : f 2 = 1

theorem Shape.right (h : Shape f) (x : ℝ) (h₂ : 2 ≤ x) : f x = f 2 :=
  le_antisymm ((h.mem x).2.trans_eq h.endval.symm) (h.mono h₂)

def Shape.change (h : Shape f) : TimeChange window f where
  U := 0
  V := 2
  start := f 0
  T := deriv f
  order := by norm_num
  supported := window_support
  initial := (h.mem _).1
  nonneg := fun _ => h.mono.deriv_nonneg
  measurable := measurable_deriv f
  integrable := slope_int h.lip
  cumulative := cumulative h.lip h.left h.right
  terminal := h.endval

structure Pair (p t : ℝ → ℝ) : Prop where
  phys : Shape p
  var : Shape t
  start : p 0 = 0
  sum : ∀ x, p x + t x = max (t 0) (min 2 x)

namespace Pair
variable {p t : ℝ → ℝ} (h : Pair p t)
include h

theorem q_mono : Monotone (fun x => p x * t x) :=
  fun x y hxy => mul_le_mul (h.phys.mono hxy) (h.var.mono hxy)
    (h.var.mem x).1 (h.phys.mem y).1

theorem q_lip : LipschitzWith 1 (fun x => p x * t x) := by
  apply GaussianPath.one_lip h.q_mono
  intro x y hxy
  have h1 := mul_le_mul_of_nonneg_left (h.var.mem y).2 (sub_nonneg.mpr (h.phys.mono hxy))
  have h2 := mul_le_mul_of_nonneg_right (h.phys.mem x).2 (sub_nonneg.mpr (h.var.mono hxy))
  have h3 : max (t 0) (min 2 y) - max (t 0) (min 2 x) ≤ y - x := by
    rcases le_total 2 x with hx|hx
    · rw [min_eq_left hx,min_eq_left (hx.trans hxy),sub_self]
      exact sub_nonneg.mpr hxy
    rw [min_eq_right hx, sub_le_iff_le_add]
    refine max_le ((le_max_left _ _).trans (le_add_of_nonneg_left (sub_nonneg.mpr hxy))) ?_
    exact (min_le_right _ _).trans (by linarith only [le_max_right (t 0) x])
  rw [← h.sum,← h.sum] at h3
  linarith only [h1,h2,h3]

theorem q_shape : Shape (fun x => p x*t x) where
  mono := h.q_mono
  lip := h.q_lip
  mem x := ⟨mul_nonneg (h.phys.mem x).1 (h.var.mem x).1,
    (mul_le_of_le_one_left (h.var.mem x).1 (h.phys.mem x).2).trans (h.var.mem x).2⟩
  left x hx := by rw [h.phys.left x hx,h.var.left x hx]
  endval := by rw [h.phys.endval,h.var.endval,one_mul]

theorem q_eq (x : ℝ) : through window (deriv (fun y => p y*t y)) x = p x*t x := by
  have he := h.q_shape.change.cumulative x
  change p x*t x = p 0*t 0 + through window (deriv (fun y => p y*t y)) x at he
  rw [h.start,zero_mul,zero_add] at he
  exact he.symm

end Pair

end RegularCapacity.LimitClock
end

/-!
# Energy clock on the original time axis
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.LimitClock

open MeasureTheory Filter Topology Set
open Projection
namespace Pair
variable {p t : ℝ → ℝ} (h : Pair p t)

def clock : Clock window where
  p₀ := 0
  P := deriv p
  Q := deriv (fun x => p x * t x)
  t := t
  start := le_rfl
  physical _ := h.phys.mono.deriv_nonneg
  reference _ := h.q_mono.deriv_nonneg
  intP := slope_int h.phys.lip
  intQ := slope_int h.q_lip
  ends := by rw [slope_total h.phys.lip,h.start,h.phys.endval,sub_zero,zero_add]
  total := by rw [slope_total h.q_lip,h.q_shape.endval,h.start,zero_mul,sub_zero]
  time := h.var.lip.continuous.measurable
  dominated x := (h.q_eq x).le.trans (mul_le_of_le_one_left (h.var.mem x).1 (h.phys.mem x).2)

theorem physical (x : ℝ) : h.clock.p x = p x := by
  have he := cumulative h.phys.lip h.phys.left h.phys.right x
  rw [h.start,through,integral_Iic_eq_integral_Iio] at he
  exact he.symm

theorem reference (x : ℝ) : h.clock.q x = p x*t x := h.q_eq x

theorem zero : ∀ᵐ x ∂window, h.clock.p x = 0 → h.clock.Q x = 0 := by
  apply through_zero_on h.clock.intQ h.clock.reference
    (measurableSet_eq_fun h.clock.measurable_p measurable_const)
  intro x hx
  change h.clock.p x = 0 at hx
  rw [h.physical] at hx
  change h.clock.q x ≤ 0
  rw [h.reference,hx,zero_mul]

end Pair

end RegularCapacity.LimitClock
end

/-!
# Product speed and unit total speed on the active interval
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.LimitClock

open MeasureTheory Filter Topology Set
open Projection
namespace Pair
variable {p t : ℝ → ℝ} (h : Pair p t)

theorem product_ae : ∀ᵐ x ∂window,
    h.clock.Q x = h.clock.P x * t x + p x * h.var.change.T x := by
  apply ae_restrict_of_ae
  filter_upwards [h.phys.lip.ae_differentiableAt_real,h.var.lip.ae_differentiableAt_real]
    with x hp ht
  exact deriv_mul hp ht

include h in
theorem active {x : ℝ} (hp : 0 < p x) : t 0 < x := by
  have hx : 0 < x := lt_of_not_ge fun he =>
    (show p x ≤ 0 from (h.phys.mono he).trans_eq h.start).not_gt hp
  have ht : t 0 < p x + t x := lt_add_of_pos_of_le hp (h.var.mono hx.le)
  rw [h.sum] at ht
  exact (lt_of_not_ge fun he => ht.not_ge
    (max_le le_rfl ((min_le_right _ _).trans he)))

theorem unit_ae : ∀ᵐ x ∂window, 0 < p x → h.clock.P x + h.var.change.T x = 1 := by
  have hI : ∀ᵐ x ∂window, x < 2 := by
    filter_upwards [window_support, (show ∀ᵐ x ∂window, x ≠ 2 from by rw [ae_iff]; simp)] with x hx hn
    exact hx.2.lt_of_ne hn
  filter_upwards [hI,ae_restrict_of_ae h.phys.lip.ae_differentiableAt_real,
    ae_restrict_of_ae h.var.lip.ae_differentiableAt_real] with x hx hp ht
  intro he
  have heq : (p+t) =ᶠ[𝓝 x] id := by
    filter_upwards [lt_mem_nhds (h.active he),gt_mem_nhds hx] with y hy hz
    change p y + t y = y
    rw [h.sum,min_eq_right (le_of_lt hz),max_eq_right (le_of_lt hy)]
  simpa only [heq.deriv_eq,deriv_id] using! (deriv_add hp ht).symm

end Pair

end RegularCapacity.LimitClock
end
