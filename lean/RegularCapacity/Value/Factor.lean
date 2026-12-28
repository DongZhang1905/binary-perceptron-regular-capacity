import RegularCapacity.Leaf.Natural

/-!
# Fixing a common space before taking a zero-deficit limit
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Value

open MeasureTheory Filter Topology Set
open ProbabilityTheory Projection Columns
open Stochastic (Integrand)
open ScalarClock (timeMeasure)
open ScalarRow (offset charge Control)
open Pulse (Batch)
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : NNReal → Ω → ℝ} {H : IsPreBrownianReal W μ}
  {P : Path} {a ε : ℝ} {p m : ℝ → ℝ} {b : ℝ → Lp ℝ 2 μ} {g : Integrand H}

open Endpoint (negative)

def Target (a ε : ℝ) : Prop :=
  ∃ (P : Path) (D : Lp ℝ 2 Canonical.law), Full P ∧
    Within (Canonical.past.past Canonical.law) a (capacityAt P.h 0) (capacityAt P.h) D ∧
      deficit (Canonical.Z + D) ≤ ε

theorem limit (ha : 0 < a) (he : ∀ ε > 0, Target a ε) : a ≤ Canonical.value :=
  (Canonical.feasible_iff ha).mp (ScalarTest.limit ha he)

omit [IsProbabilityMeasure μ] in
theorem lift (H : IsPreBrownianReal W μ) (X : Lp ℝ 2 Canonical.law) :
    deficit (observation (Canonical.sample_law H) X) = deficit X := by
  rw [deficit,deficit]
  have hm : Measurable (fun ω => negative (X ω)) :=
    measurable_const.max (Lp.stronglyMeasurable X).measurable.neg
  exact (integral_congr_ae ((Lp.coeFn_compMeasurePreserving X
    (Canonical.sample_law H)).fun_comp negative)).trans
    (Polarization.pull (Canonical.sample_law H) hm.aestronglyMeasurable)

omit [IsProbabilityMeasure μ] in
theorem factor (ha : 0 < a) (hp : Full P) {D : Lp ℝ 2 μ}
    (hh : Within (Bridge.filtration H) a (capacityAt P.h 0) (capacityAt P.h) D)
    (hd : deficit (RegularCapacity.Positive.endpoint H + D) ≤ ε) : Target a ε := by
  obtain ⟨X,_,rfl⟩ := Canonical.factor (Canonical.sample_law H) (Canonical.sigma H _)
    (Canonical.terminal (P := P) ha hh)
  refine ⟨P,X,hp,(Canonical.budgets _ (Canonical.sigma H) _ _ _ _).mp hh,?_⟩
  rw [← Canonical.endpoint_eq H,← map_add,lift] at hd
  exact hd

theorem lower (ha : 0 < a) {L : ℝ → Law} (hc : Subpath.Curve L m)
    (hr : ScalarTest.Adapted H p b) (hm : AEStronglyMeasurable b timeMeasure)
    (hb : ∀ᵐ t ∂timeMeasure, a * charge H p b g t ≤ m t ^ 2)
    (hd : deficit (RegularCapacity.Positive.endpoint H + offset H p b g) ≤ ε) :
    Target a ε := by
  obtain ⟨P,hp,_,he⟩ := hc.realize
  exact factor ha hp (hr.within hm ha (P.integrable_sq 0 1)
    (hb.and he |>.mono fun _ h => h.1.trans h.2)) hd

end RegularCapacity.Value
end

/-!
# The zero-deficit threshold with realized columns and rows on the variance clock
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Value

open MeasureTheory Filter Topology Set
open ProbabilityTheory Projection Columns
open Stochastic (Integrand)
open ScalarClock (timeMeasure)
open ScalarRow (offset charge Control)
open Pulse (Batch)
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : NNReal → Ω → ℝ} {H : IsPreBrownianReal W μ}
  {P : Path} {a ε : ℝ} {p m : ℝ → ℝ} {b : ℝ → Lp ℝ 2 μ} {g : Integrand H}

/-- Brownian columns with a finite independent seed, and normalized rows. -/
def Finite (H : IsPreBrownianReal W μ) (a : ℝ) : Prop :=
  ∀ ε > 0, ∃ (S : Batch Canonical.law) (p : ℝ → ℝ) (b : ℝ → Lp ℝ 2 μ) (g : Integrand H),
    S.Standard ∧ Control H p b g ∧
    (∀ᵐ t ∂timeMeasure, a * charge H p b g t ≤ S.speed t ^ 2) ∧
    deficit (RegularCapacity.Positive.endpoint H + offset H p b g) ≤ ε

theorem threshold (H : IsPreBrownianReal W μ) (ha : 0 < a) :
    Finite H a ↔ a ≤ Canonical.value := by
  constructor
  · intro hu
    apply limit ha
    intro ε hε
    obtain ⟨S,p,b,g,hS,hc,hb,hd⟩ := hu ε hε
    exact lower ha (Leaf.population S hS) (ScalarTest.adapted hc) hc.measurable hb hd
  intro h
  obtain ⟨p,_,hp⟩ := Weave.sufficient H ha h
  intro ε hε
  obtain ⟨S,b,g,hh⟩ := hp ε hε
  exact ⟨S,p,b,g,hh⟩

/-- The same lower estimate allows *any* filtered Brownian column
space. Both underlying spaces can change with the requested accuracy. -/
theorem filtered {Ξ : Type*} [mΞ : MeasurableSpace Ξ] {ν : Measure Ξ}
    [IsProbabilityMeasure ν] {V : NNReal → Ξ → ℝ} {F : Filtration NNReal mΞ}
    (B : IsFilteredPreBrownian V F ν) (f : Predictable.Space ν F 1)
    (ha : 0 < a) (hs : Leaf.Sign B f) (hu : ∀ᵐ t ∂timeMeasure, Leaf.rate f t = 1)
    (hr : ScalarTest.Adapted H p b) (hm : AEStronglyMeasurable b timeMeasure)
    (hb : ∀ᵐ t ∂timeMeasure, a * charge H p b g t ≤ Leaf.mean f t ^ 2)
    (hd : deficit (RegularCapacity.Positive.endpoint H + offset H p b g) ≤ ε) :
    Target a ε :=
  lower ha (Leaf.curve B f hs hu) hr hm hb hd

/-- A strictly positive lower bound uniform in the filtered column model
and the natural Brownian row space follows by compactness. -/
theorem separated (ha : 0 < a) (h : Canonical.value < a) :
    ∃ ε > 0, ¬Target a ε := by
  by_contra! he
  exact h.not_ge (limit ha he)

end RegularCapacity.Value
end
