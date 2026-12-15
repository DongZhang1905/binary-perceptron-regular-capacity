import RegularCapacity.Projection.Revealed
import RegularCapacity.Projection.Budget
import RegularCapacity.Endpoint.Sample

/-!
# Putting a smoothed row on the column clock

The same deterministic rates work at every smoothing scale. Only
positive physical times require a rate identification. Before then
the reference speed and the drift vanish.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Projection

open MeasureTheory Filter Topology

open Endpoint Spectral Set

variable {m : Measure ℝ} {a : ℝ} {h : ℝ → ℝ}

def capacityAt (h : ℝ → ℝ) (r : ℝ) : ℝ := ∫ s in Ioc r 1, (h s)^2

structure Link (m : Measure ℝ) (a : ℝ) (h : ℝ → ℝ) where
  C : Clock m
  reveal : TimeChange m C.t
  R : ℝ → Rates
  state : ℝ → ℝ → ℝ
  integrable : IntegrableOn (fun s => h s^2) (Ioc 0 1)
  zero : ∀ᵐ x ∂m, C.p x = 0 → C.Q x = 0
  data : ∀ᵐ x ∂m, 0 < C.p x →
    RowLaw (R x) (C.Q x) (state x) ∧ (R x).a = a ∧
    (R x).p = C.p x ∧ (R x).P = C.P x ∧ (R x).T = reveal.T x ∧
    (affinity (R x).col (R x).m (R x).k)^2 ≤ (h (C.t x))^2

def Link.Joint (L : Link m a h) : Prop :=
  ∀ᵐ x ∂m, 0 < L.C.p x → (L.R x).a*(L.R x).cost ≤ (L.R x).budget

def Link.w (L : Link m a h) (x : ℝ) := L.reveal.T x*(h (L.C.t x))^2

theorem Clock.measurable_p (C : Clock m) : Measurable C.p := by
  apply Monotone.measurable
  intro x y hx
  exact add_le_add_right (setIntegral_mono_set C.intP.integrableOn
    (Eventually.of_forall C.physical) (Eventually.of_forall (Iio_subset_Iio hx))) _

variable {Ξ J : Type*} [MeasurableSpace Ξ] [MeasurableSpace J]
variable {ν : Measure Ξ} {κ : Measure J} [IsFiniteMeasure κ]
variable {K : ℝ → J → ℝ} {b v : ℝ → Lp ℝ 2 ν} {L : Link m a h}

structure Marginals (L : Link m a h) (κ : Measure J) (K : ℝ → J → ℝ)
    (b v : ℝ → Lp ℝ 2 ν) : Prop where
  kernel : Smoothing κ K
  sample : ∀ᵐ x ∂m, 0 < L.C.p x →
    Nonempty (Sample (L.R x) (L.C.Q x) (L.state x) κ K (b x) (v x))
  still : ∀ᵐ x ∂m, L.C.p x = 0 → (∀ᵐ ω ∂ν, b x ω = 0 ∧ 0 ≤ v x ω)
  measurable : AEStronglyMeasurable (cost L.C b v) m

namespace Marginals

variable (H : Marginals L κ K b v)
include H

omit [IsFiniteMeasure κ] in
theorem flat : ∀ᵐ x ∂m, L.C.P x = 0 → ∀ᵐ ω ∂ν, b x ω = 0 := by
  filter_upwards [H.sample,H.still,L.data] with x hs hz hd
  intro hx
  rcases (L.C.nonneg x).eq_or_lt with hp|hp
  · filter_upwards [hz hp.symm] with ω hw
    exact hw.1
  obtain ⟨hrow,_,_,hP,_⟩ := hd hp
  obtain ⟨S⟩ := hs hp
  filter_upwards [S.drift] with ω hw
  exact hw.trans (Flux.flat (hrow.flat (hP.trans hx)) _)

omit [IsFiniteMeasure κ] in
theorem zero : ∀ᵐ x ∂m, L.C.p x = 0 → ∀ᵐ ω ∂ν, √(L.C.Q x) ≤ v x ω := by
  filter_upwards [L.zero,H.still] with x hz hs
  intro hp
  rw [hz hp, Real.sqrt_zero]
  filter_upwards [hs hp] with ω hw
  exact hw.2

theorem charged (hjoint : L.Joint) :
    ∀ᵐ x ∂m, a*cost L.C b v x ≤ L.w x := by
  filter_upwards [H.sample,H.still,L.data,hjoint] with x hs hz hd hj
  rcases (L.C.nonneg x).eq_or_lt with hp|hp
  · have he : (∫ ω, (b x ω)^2 ∂ν) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hz hp.symm] with ω hω
      simp [hω.1]
    rw [cost,he,hp.symm,zero_div,div_zero,add_zero,mul_zero]
    exact mul_nonneg (L.reveal.nonneg _) (sq_nonneg _)
  obtain ⟨hrow,ha,hp',hP,hT,hf⟩ := hd hp
  obtain ⟨S⟩ := hs hp
  have hc := S.charge hrow H.kernel (hj hp)
  rw [ha,hp',hP,Rates.budget,hT] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left hf (L.reveal.nonneg x))

end Marginals
end RegularCapacity.Projection
end
