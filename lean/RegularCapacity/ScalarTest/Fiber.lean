import RegularCapacity.ScalarRow.Terminal

/-!
# Disintegration of the predictable Hilbert space over real time
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.ScalarTest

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
open ScalarRow (reference_mem offset)

open scoped Classical

def fiber (f : Integrand H) (r : ℝ) : Lp ℝ 2 μ :=
  if h : MemLp (fun ω => f (r.toNNReal,ω)) 2 μ then h.toLp _ else 0

theorem fiber_ae (f : Integrand H) :
    ∀ᵐ r ∂timeMeasure, ⇑(fiber H f r) =ᵐ[μ] fun ω => f (r.toNNReal,ω) := by
  rw [timeMeasure,← Carry.time_law,MathFin.ItoIntegralL2.measurableEmbedding_nnrealCoe.ae_map_iff]
  have hi := memLp_prod_of_lp 1 (Stochastic.past H) f
  filter_upwards [hi.integrable_sq.prod_right_ae,hi.aestronglyMeasurable.prodMk_left]
    with t ht hm
  have hu := (memLp_two_iff_integrable_sq hm).mpr ht
  rw [fiber,Real.toNNReal_coe,dite_eq_left hu]
  exact hu.coeFn_toLp

theorem fiber_add (f g : Integrand H) :
    ∀ᵐ r ∂timeMeasure, fiber H (f+g) r = fiber H f r + fiber H g r := by
  filter_upwards [fiber_ae H (f+g),fiber_ae H f,fiber_ae H g,
    ScalarRow.slice H (R := fun z => (f+g : Integrand H) z = f z + g z) (Lp.coeFn_add f g)] with t ht hf hg he
  apply Lp.ext
  filter_upwards [ht,hf,hg,he,Lp.coeFn_add (fiber H f t) (fiber H g t)] with ω ha hb hc hd hh
  rw [ha,hd,hh,Pi.add_apply,hb,hc]

theorem fiber_energy (f : Integrand H) :
    (fun r => ‖fiber H f r‖ ^ 2) =ᵐ[timeMeasure] Carry.density H f := by
  filter_upwards [fiber_ae H f] with t ht
  rw [Projection.norm_sq]
  exact integral_congr_ae (ht.fun_comp (· ^ 2))

theorem integrable (f : Integrand H) :
    Integrable (Carry.density H f) timeMeasure := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (Carry.integrable H 1 f)
  rwa [show Carry.rate H 1 f = Carry.density H f by ext t; simp [Carry.rate]] at hi

theorem square (f : Integrand H) :
    Integrable (fun r => ‖fiber H f r‖ ^ 2) timeMeasure ∧
    (∫ r, ‖fiber H f r‖ ^ 2 ∂timeMeasure) = ‖f‖ ^ 2 :=
  ⟨(integrable H f).congr (fiber_energy H f).symm,
    (integral_congr_ae (fiber_energy H f)).trans (Carry.total H f).symm⟩

end RegularCapacity.ScalarTest
end

/-!
# The bilinear form follows by polarization with common exceptional sets
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.ScalarTest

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
open ScalarRow (reference_mem offset)

theorem bracket (f g : Integrand H) :
    Integrable (fun r => ⟪fiber H f r,fiber H g r⟫_ℝ) timeMeasure ∧
    (∫ r, ⟪fiber H f r,fiber H g r⟫_ℝ ∂timeMeasure) = ⟪f,g⟫_ℝ := by
  obtain ⟨ha,ha'⟩ := square H (f+g)
  obtain ⟨hb,hb'⟩ := square H f
  obtain ⟨hc,hc'⟩ := square H g
  have he : (fun r => ⟪fiber H f r,fiber H g r⟫_ℝ) =ᵐ[timeMeasure]
      fun r => (‖fiber H (f+g) r‖^2 - ‖fiber H f r‖^2 - ‖fiber H g r‖^2) / 2 := by
    filter_upwards [fiber_add H f g] with r hr
    rw [hr,norm_add_sq_real]
    ring
  refine ⟨(((ha.sub hb).sub hc).div_const 2).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_div]
  erw [integral_sub (ha.sub hb) hc,integral_sub ha hb,
    ha',hb',hc',norm_add_sq_real]
  ring

theorem lifted (h : Schedule p) (f g : Integrand H) :
    Integrable (fun t => h.clock.Q t * ⟪fiber H f (h.clock.q t),fiber H g (h.clock.q t)⟫_ℝ)
      timeMeasure ∧
    (∫ t, h.clock.Q t * ⟪fiber H f (h.clock.q t),fiber H g (h.clock.q t)⟫_ℝ
      ∂timeMeasure) = ⟪f,g⟫_ℝ :=
  ⟨h.change.pullback (bracket H f g).1,
    (h.change.total_eq (bracket H f g).1).trans (bracket H f g).2⟩

end RegularCapacity.ScalarTest
end

/-!
# Exact tail substitution without a positive lower bound on the clock speed
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.ScalarTest

open MeasureTheory Filter Topology Set
open ScalarClock
variable {p : ℝ → ℝ} {r t : ℝ}
open ScalarRow (reference_mem)

open Projection

theorem in_unit (h : Schedule p) (x : ℝ) : h.clock.q x ∈ Icc (0:ℝ) 1 := by
  rw [h.q_eq]
  exact reference_mem h (clamp_mem x)

theorem tail (h : Schedule p) {c : ℝ → ℝ} (hi : Integrable c timeMeasure) (x : ℝ) :
    (∫ t in Ioi x, h.clock.Q t * c (h.clock.q t) ∂timeMeasure) =
    ∫ r in Ioc (h.clock.q x) 1, c r := by
  have hm := h.change.tail_eq hi (h.clock.q x)
  rw [show h.change.start = 0 from rfl,max_eq_right (in_unit h x).1] at hm
  refine Eq.trans ?_ hm
  have hs := measurableSet_lt (measurable_const (a := h.clock.q x)) h.change.monotone.measurable
  rw [← integral_indicator measurableSet_Ioi,← integral_indicator hs]
  refine integral_congr_ae ?_
  filter_upwards [inside,h.zero] with t ht he
  by_cases hu : x < t
  · rw [Set.indicator_of_mem (show t ∈ Ioi x from hu)]
    rcases (h.range (Ioo_subset_Icc_self ht)).1.eq_or_lt with hp|hp
    · have hv : h.clock.Q t = 0 := (he hp.symm).2
      by_cases hs' : h.clock.q x < h.clock.q t
      · rw [Set.indicator_of_mem hs'];rfl
      rw [Set.indicator_of_notMem hs',hv,zero_mul]
    have hxt : clamp x < t :=
      max_lt ht.1 (lt_of_le_of_lt (min_le_right _ _) hu)
    have hx : h.clock.q x < h.clock.q t := by
      have hh := h.mono (clamp_mem x) (Ioo_subset_Icc_self ht) hxt.le
      rw [h.q_eq,h.q_eq,clamp_eq (Ioo_subset_Icc_self ht)]
      exact (mul_le_mul_of_nonneg_left hh (clamp_mem x).1).trans_lt
        (mul_lt_mul_of_pos_right hxt hp)
    rw [Set.indicator_of_mem hx];rfl
  rw [Set.indicator_of_notMem hu,
    Set.indicator_of_notMem (not_lt.mpr (h.change.monotone (le_of_not_gt hu)))]

end RegularCapacity.ScalarTest
end

/-!
# The dual moments for the time-changed Brownian martingale
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.ScalarTest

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
open ScalarRow (reference_mem offset)

def M (h : Schedule p) (x : ℝ) (f : Integrand H) (t : ℝ) :=
  forecast H x f (h.clock.q t)

def z (h : Schedule p) (f : Integrand H) (t : ℝ) :=
  fiber H f (h.clock.q t)

theorem total (x : ℝ) (f : Integrand H) :
    ‖Carry.correction H x f‖ ^ 2 = x ^ 2 + ‖f‖ ^ 2 := by
  have ht := Carry.total_identity H x 1 f
  rw [show Carry.rate H 1 f = Carry.density H f by ext t; simp [Carry.rate],← Carry.total] at ht
  simpa only [one_mul] using ht

def moments (h : Schedule p) (x : ℝ) (f : Integrand H) :
    Moments h.clock (M H h x f) (z H h f) (‖Carry.correction H x f‖ ^ 2) where
  h₀ := x ^ 2
  initial := sq_nonneg _
  response := h.change.pullback (square H f).1
  terminal := by
    have he : (∫ t, h.clock.Q t * ‖z H h f t‖^2 ∂timeMeasure) = ‖f‖^2 :=
      (h.change.total_eq (square H f).1).trans (square H f).2
    rw [he,total]
  isometry t := by
    have hi : Integrable (fun u => h.clock.Q u * ‖z H h f u‖^2) timeMeasure :=
      h.change.pullback (square H f).1
    have hu := integral_add_compl (measurableSet_Iic (a := t)) hi
    have he : (∫ t, h.clock.Q t * ‖z H h f t‖^2 ∂timeMeasure) = ‖f‖^2 :=
      (h.change.total_eq (square H f).1).trans (square H f).2
    have ha : (∫ u in Ioi t, h.clock.Q u * ‖z H h f u‖^2 ∂timeMeasure) =
        ∫ r in Ioc (h.clock.q t) 1, Carry.density H f r := by
      refine (tail h (square H f).1 t).trans (integral_congr_ae ?_)
      exact ae_mono (Measure.restrict_mono (Ioc_subset_Ioc (in_unit h t).1 le_rfl) le_rfl)
        (fiber_energy H f)
    rw [compl_Iic,he,ha] at hu
    have hr := Carry.residual_identity H x 1 f (in_unit h t)
    rw [show Carry.rate H 1 f = Carry.density H f by ext t; simp [Carry.rate],one_mul] at hr
    have hd := Bridge.energy_decomp (Bridge.filtration H) (h.clock.q t) (Carry.correction H x f)
    rw [hr,total] at hd
    unfold M forecast Projection.through
    linarith only [hd,hu]

end RegularCapacity.ScalarTest
end
