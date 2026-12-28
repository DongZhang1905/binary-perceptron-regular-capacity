import RegularCapacity.Physical.Construction
import RegularCapacity.Value.Factor
import RegularCapacity.Exact.Success

/-!
# A zero-deficit threshold on the original time scale
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Physical

open MeasureTheory Filter Topology Set
open ProbabilityTheory Predictable Columns
open MathFin.FilteredIto.CommonPredictable MathFin.FilteredIto.CommonIntegral
open MathFin.FilteredIto.CommonL2 MathFin.FilteredIto.CommonProcessGeneral
open MathFin.ItoIntegralL2 hiding timeMeasure
open scoped InnerProductSpace
open Innovation (J)
open ScalarClock (timeMeasure)
open Smoothing (normal)
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filtration NNReal mΩ} {W : NNReal → Ω → ℝ} {s t : NNReal}
  {a : ℝ} {f : Space μ F 1}
open Noise (head)
variable {V : NNReal → Ω → ℝ} {H : IsPreBrownianReal V μ} {B : IsFilteredPreBrownian W F μ}
  {C : Warp.Clock} {D : Lp ℝ 2 μ} {x y : ℝ} {u v : NNReal}
open Stochastic (Integrand ito)
open RegularCapacity.Positive (natural)
open scoped Classical
open Projection (Information)
open ScalarClock (q velocity Schedule forecast)
variable {g : Space μ F 1} {k : Integrand H} {p : ℝ → ℝ}
open Projection (Admissible deficit Within capacityAt)
open ScalarTest (drift)
open ScalarClock (velocity_nonneg)
variable {b : ℝ → Lp ℝ 2 μ} {w : ℝ → ℝ} {ε : ℝ}

theorem necessary (B : IsFilteredPreBrownian W F μ) (ha : 0 < a) (hr : Row p b g)
    {L : ℝ → Law} (hl : Subpath.Curve L w)
    (hc : ∀ᵐ t ∂timeMeasure, a * cost p b g t ≤ w t ^ 2)
    (hd : deficit (terminal B hr.clock b g) ≤ ε) : Value.Target a ε := by
  obtain ⟨P,hp,_,he⟩ := hl.realize
  let H := Warp.motion B.toIsPreBrownianReal (Warp.Clock.schedule hr.clock)
  have hh := forward B (Warp.Clock.schedule hr.clock)
  refine Value.factor ha hp (hr.within hh ha (P.integrable_sq 0 1)
    ((hc.and he).mono fun _ hx => hx.1.trans hx.2)) ?_
  rw [hh.endpoint] at hd
  exact (reduce H _).trans hd

theorem filtered {Ξ : Type*} [mΞ : MeasurableSpace Ξ] {ν : Measure Ξ}
    [IsProbabilityMeasure ν] {X : NNReal → Ξ → ℝ} {G : Filtration NNReal mΞ}
    (U : IsFilteredPreBrownian X G ν) (f : Space ν G 1)
    (B : IsFilteredPreBrownian W F μ) (ha : 0 < a)
    (hs : Leaf.Sign U f) (hu : ∀ᵐ t ∂timeMeasure, Leaf.rate f t = 1) (hr : Row p b g)
    (hc : ∀ᵐ t ∂timeMeasure, a * cost p b g t ≤ Leaf.mean f t ^ 2)
    (hd : deficit (terminal B hr.clock b g) ≤ ε) : Value.Target a ε :=
  necessary B ha hr (Leaf.curve U f hs hu) hc hd

/-- A finite uniform independent seed on the column side and no extra row
information. The variance and volatility are specified in physical time. -/
def Zero (a : ℝ) : Prop :=
  ∀ ε > 0, ∃ (S : Pulse.Batch Canonical.law) (W : NNReal → Canonical.Paths → ℝ)
    (F : Filtration NNReal (inferInstance : MeasurableSpace Canonical.Paths))
    (B : IsFilteredPreBrownian W F Canonical.law)
    (p : ℝ → ℝ) (b : ℝ → Lp ℝ 2 Canonical.law) (g : Space Canonical.law F 1) (hr : Row p b g),
    F = natFiltration B.measurable_eval ∧ S.Standard ∧
      (∀ᵐ t ∂timeMeasure, a * cost p b g t ≤ S.speed t ^ 2) ∧
      deficit (terminal B hr.clock b g) ≤ ε

theorem threshold (ha : 0 < a) : Zero a ↔ a ≤ Canonical.value := by
  constructor
  · intro h
    apply Value.limit ha
    intro ε he
    obtain ⟨S,W,F,B,p,b,g,hr,_,hh,hc,hd⟩ := h ε he
    exact necessary B ha hr (Leaf.population S hh) hc hd
  intro h ε he
  obtain ⟨p,hp,hu⟩ := Weave.sufficient Canonical.observations ha h
  obtain ⟨W,F,B,hF,hB⟩ := backward Canonical.observations (moving hp)
  obtain ⟨S,b,k,hS,hk,hc,hd⟩ := hu ε he
  refine ⟨S,W,F,B,p,b,_,Aligned.row hk hB,hF,hS,?_,?_⟩
  · filter_upwards [hc,Aligned.budget hk hB] with t ht hv
    rwa [hv]
  rwa [Aligned.final_eq hk hB]

end RegularCapacity.Physical
end

/-!
# The physical control threshold and the regular algorithmic capacity
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Physical

open MeasureTheory Filter Topology Set
open ProbabilityTheory Predictable
open ScalarClock (timeMeasure)

theorem maximum : IsGreatest {a | 0 < a ∧ Zero a} Exact.value := by
  rw [Exact.equality]
  have h := Canonical.maximum.1.1
  exact ⟨⟨h,(threshold h).mpr le_rfl⟩,fun _ hh => (threshold hh.1).mp hh.2⟩

universe u v

/-- The positive gap is chosen before the two filtered spaces, the
time change and the controls, including the initial information. -/
theorem separated {a : ℝ} (ha : Exact.value < a) :
    ∃ ε > 0, ∀ {Ξ : Type u} [mΞ : MeasurableSpace Ξ] {ν : Measure Ξ}
      [IsProbabilityMeasure ν] {X : NNReal → Ξ → ℝ} {G : Filtration NNReal mΞ}
      (U : IsFilteredPreBrownian X G ν) (f : Space ν G 1)
      {Ω : Type v} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {W : NNReal → Ω → ℝ} {F : Filtration NNReal mΩ} (B : IsFilteredPreBrownian W F μ)
      {p : ℝ → ℝ} {b : ℝ → Lp ℝ 2 μ} {g : Space μ F 1} (hr : Row p b g),
      Leaf.Sign U f → (∀ᵐ t ∂timeMeasure, Leaf.rate f t = 1) →
      (∀ᵐ t ∂timeMeasure, a * cost p b g t ≤ Leaf.mean f t ^ 2) →
      ε < Projection.deficit (terminal B hr.clock b g) := by
  rw [Exact.equality] at ha
  have h := Canonical.maximum.1.1.trans ha
  obtain ⟨ε,he,hg⟩ := Value.separated h ha
  refine ⟨ε,he,?_⟩
  intro Ξ mΞ ν _ X G U f Ω mΩ μ _ W F B p b g hr hs hu hc
  exact lt_of_not_ge fun hd => hg (filtered U f B h hs hu hr hc hd)

end RegularCapacity.Physical
end
