import RegularCapacity.Smoothing.First

/-!
# The complete row data at first contact
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Smoothing

open MeasureTheory Filter Topology Set
open Polarization Bridge Remaining
open ProbabilityTheory Projection RegularCapacity.Positive
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}
variable {B : NNReal → Ω → ℝ}
open Brownian Tightness
variable (H : IsPreBrownianReal B μ) {s t r : NNReal}
variable [IsProbabilityMeasure μ] {P : Columns.Path} {D : Lp ℝ 2 μ}
variable {q : NNReal}
variable {U f : ℝ → ℝ}

def cost (H : IsPreBrownianReal B μ) (q : NNReal) (U : ℝ → ℝ) :=
  threshold (natural H) (endpoint H)*energy (deriv (displacement q U))/q

structure Initial (H : IsPreBrownianReal B μ) (D : Lp ℝ 2 μ) (P : Columns.Path)
    (q : NNReal) (U : ℝ → ℝ) : Prop where
  contact : Contact (row H D) (capacityAt P.h) q
  nonneg : ∀ x, 0 ≤ U x
  mono : Monotone U
  lipschitz : LipschitzWith 1 U
  payoff : Represents H D q U
  predictions : ∀ t ≤ q, ⇑((filtration H).predict t D) =ᵐ[μ]
    (fun ω => heat t q (shift U) (obs H t ω))
  energy_eq : threshold (natural H) (endpoint H)*energy (displacement q U) =
    ∫ s in Ioc 0 (q:ℝ), P.h s^2
  pos : 0 < cost H q U
  limit : Tendsto (fun u => Slack.avg (row H D) u q) (𝓝[<] (q:ℝ)) (𝓝 (cost H q U))
  column : ∀ c : ℝ, Tendsto (fun u => Slack.avg (capacityAt P.h) u q) (𝓝[<] (q:ℝ)) (𝓝 c) →
    cost H q U ≤ c

theorem initial (hd : Optimum (natural H) (endpoint H) P D) :
    ∃! q : NNReal, ∃ U, Initial H D P q U := by
  obtain ⟨q,hq,hu⟩ := first_contact H hd
  obtain ⟨U,hn,hm,hl,he⟩ := shape H hq.pos hq.lt.le hd hq.before
  refine ⟨q,⟨U,hq,hn,hm,hl,he,fun _ ht => before H ht hl.continuous.measurable he,
    equality H hd hq.lt.le he hl.continuous.measurable hq.eq,
    rate_positive H hq.pos hq.lt.le hd hq.before hm hl he,left_rate H hq.pos hm hl he,
    fun _ hc => rate_le H hq.pos hq.before hq.eq hm hl he hc⟩,?_⟩
  rintro t ⟨V,h⟩
  exact hu t h.contact

theorem exists_initial :
    ∃ P D q U, Optimum (natural H) (endpoint H) P D ∧ Initial H D P q U := by
  obtain ⟨P,D,h⟩ := exists_optimum H (revealed H) (endpoint_ae H)
  obtain ⟨q,⟨U,hu⟩,_⟩ := initial H h
  exact ⟨P,D,q,U,h,hu⟩

end RegularCapacity.Smoothing
end
