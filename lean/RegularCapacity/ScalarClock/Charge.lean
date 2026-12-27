import RegularCapacity.ScalarClock.Rate
import RegularCapacity.Carry.Maximum

/-!
# Differentiating the implicit budget identity on the correct full-measure set
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.ScalarClock

open MeasureTheory Filter Topology Set
open Slack
variable {B C : ℝ → ℝ} {Q s t u v w : ℝ} {p : ℝ → ℝ}

variable {b c : ℝ → ℝ}

theorem balance (h : Data B C Q) (hp : Match B C p)
    (hb : ∀ᵐ t ∂timeMeasure, HasDerivAt B (-b t) t)
    (hc : ∀ᵐ t ∂timeMeasure, HasDerivAt C (-c t) t) :
    ∀ᵐ t ∂timeMeasure, velocity p t * (C 0-B (q p t)) + p t * velocity (q p) t * b (q p t) =
      c t := by
  have hs := matched h hp
  filter_upwards [inside,hs.ae,hs.reference.ae,hs.ae_pull (fun _ => positive h hp) hb,hc]
    with t ht hd he hf hg
  have h₁ := hd.fun_mul ((hf.comp t he).const_sub (C 0))
  have h₂ := hg.const_sub (C 0)
  have heq : (fun s => p s * (C 0 - (B ∘ q p) s)) =ᶠ[𝓝 t] fun s => C 0-C s := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hst
    exact (hp s hst).2
  have hu := (h₁.congr_of_eventuallyEq heq.symm).unique h₂
  simp only [Function.comp_apply] at hu
  linarith only [hu]

theorem charged {a : ℝ} {E V : ℝ → ℝ} (h : Data B C Q) (hp : Match B C p)
    (hb : ∀ᵐ t ∂timeMeasure, HasDerivAt B (-(a * V t)) t)
    (hc : ∀ᵐ t ∂timeMeasure, HasDerivAt C (-c t) t)
    (hE : ∀ t, C 0-B t = a*E t) :
    ∀ᵐ t ∂timeMeasure, a*(velocity p t * E (q p t) +
      velocity (q p) t / p t * (p t ^ 2 * V (q p t))) = c t := by
  filter_upwards [balance (b := fun t => a*V t) h hp hb hc,inside] with t ht hm
  have hv := positive h hp (show t ∈ Ioc (0:ℝ) 1 from ⟨hm.1,hm.2.le⟩)
  rw [← ht,hE]
  field_simp


end RegularCapacity.ScalarClock
end

/-!
# One scalar schedule for every maximizer of the remaining-variance problem
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.ScalarClock

open MeasureTheory Filter Topology Set
open ProbabilityTheory Projection
open Stochastic (Integrand)
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : NNReal → Ω → ℝ} (H : IsPreBrownianReal W μ)
  {P : Columns.Path} {x Q t : ℝ} {f : Integrand H} {p : ℝ → ℝ}

def forecast (x : ℝ) (f : Integrand H) (t : ℝ) :=
  (Bridge.filtration H).predict t (Carry.correction H x f)

structure Calibration (P : Columns.Path) (x : ℝ) (f : Integrand H)
    (p : ℝ → ℝ) (Q : ℝ) : Prop where
  cut : Q ∈ Ioo (0:ℝ) 1
  profile : Data (Bridge.row H (Carry.correction H x f)) (capacityAt P.h) Q
  levels : Match (Bridge.row H (Carry.correction H x f)) (capacityAt P.h) p
  initial : p 0 = 0
  schedule : Schedule p
  increasing : StrictMonoOn (q p) (Icc 0 1)
  positive : ∀ t ∈ Ioc (0:ℝ) 1, 0 < p t
  final : ∀ t ∈ Icc Q 1, p t = 1
  energy : ∀ᵐ t ∂timeMeasure, Canonical.value *
      (velocity p t * ‖forecast H x f (q p t)‖ ^ 2 +
        velocity (q p) t / p t * (p t^2 * Carry.density H f (q p t))) = P.h t ^ 2

theorem current (ha : Carry.Feasible H Canonical.value P x f) (t : ℝ) :
    capacityAt P.h 0 - Bridge.row H (Carry.correction H x f) t =
      Canonical.value * ‖forecast H x f t‖ ^ 2 := by
  have he := (Carry.optimum_of_feasible H ha).total H
    (Positive.revealed H) (Positive.endpoint_ae H)
  rw [← he,Bridge.row,Canonical.same_value,← mul_sub,forecast]
  have hz := Bridge.energy_decomp (Bridge.filtration H) t (Carry.correction H x f)
  rw [← hz,add_sub_cancel_left]

theorem calibrate (ha : Carry.Feasible H Canonical.value P x f) :
    ∃ p Q, Calibration H P x f p Q := by
  have hd := Carry.optimum_of_feasible H ha
  obtain ⟨Q,⟨hQ,hc⟩,_⟩ := Midpoint.unique_switch H hd
  have h : Data (Bridge.row H (Carry.correction H x f)) (capacityAt P.h) Q := by
    refine ⟨Midpoint.costs H hd,hc,(Bridge.antitone H _).antitoneOn _,?_⟩
    intro s _ t ht hst
    linarith only [Retiming.split_at P hst ht.2,Retiming.spent_le P hst]
  obtain ⟨p,hp⟩ := exists_match h
  refine ⟨p,Q,hQ,h,hp,start h hp,matched h hp,strict h hp,fun _ => positive h hp,
    fun _ => later h hp,?_⟩
  refine charged (E := fun r => ‖forecast H x f r‖^2) (V := Carry.density H f)
    (c := fun t => P.h t^2) h hp ?_ ?_ (current H ha)
  · filter_upwards [inside,ae_restrict_of_ae (Carry.derivative H x f)] with t ht ht'
    exact ht' ht
  filter_upwards [inside,ae_restrict_of_ae (Midpoint.column_deriv P)] with t ht ht'
  exact ht' ht

end RegularCapacity.ScalarClock
end
