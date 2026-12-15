import RegularCapacity.Smoothing.Switch

/-!
# An interior first contact for every optimal pair, before any column comparison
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

theorem terminal (hd : Optimum (natural H) (endpoint H) P D) :
    row H D 1 = capacityAt P.h 1 := by
  have hc : capacityAt P.h 1 = 0 := by simp [capacityAt]
  have hn : 0 ≤ row H D 1 := mul_nonneg (Bridge.pos H).le (sq_nonneg _)
  exact le_antisymm (hd.admissible.2 1 ⟨zero_le_one,le_rfl⟩) (hc.le.trans hn)

theorem no_final (hd : Optimum (natural H) (endpoint H) P D)
    (hs : ∀ u ∈ Ico (0:ℝ) 1, row H D u < capacityAt P.h u) : False := by
  have hp : 0 < row H D 0 := mul_pos (Bridge.pos H) (nonconstant H hd.terminal)
  have hi : ∀ᶠ s in 𝓝[<] (1:ℝ), s ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  obtain ⟨s,hs',ht⟩ := (hi.and (Entropy.uniform hp)).exists
  have hu := to_endpoint H (q := 1) le_rfl hd hs hs'
  rw [NNReal.coe_one,Slack.avg,Slack.avg,terminal H hd,show capacityAt P.h 1 = 0 by simp [capacityAt],
    sub_zero,sub_zero,div_le_div_iff₀ hs'.1 (sub_pos.2 hs'.2)] at hu
  have hb : row H D s < (1-s)*row H D 0 :=
    (hs s ⟨hs'.1.le,hs'.2⟩).trans (ht P hd.full)
  linarith only [hu,hb]

structure Contact (b c : ℝ → ℝ) (q : NNReal) : Prop where
  pos : 0 < q
  lt : q < 1
  before : ∀ u ∈ Ico 0 (q:ℝ), b u < c u
  eq : b q = c q

theorem first_contact (hd : Optimum (natural H) (endpoint H) P D) :
    ∃! q, Contact (row H D) (capacityAt P.h) q := by
  let S := {u | u ∈ Icc (0:ℝ) 1 ∧ row H D u = capacityAt P.h u}
  have hc : IsCompact S := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_eq (Bridge.continuous H hd) (capacity_continuous P)) (fun _ h => h.1)
  obtain ⟨x,⟨hx,he⟩,hl⟩ := hc.exists_isLeast ⟨1,⟨zero_le_one,le_rfl⟩,terminal H hd⟩
  have hs : ∀ u ∈ Ico 0 x, row H D u < capacityAt P.h u := by
    intro u hu
    have h : u ∈ Icc (0:ℝ) 1 := ⟨hu.1,hu.2.le.trans hx.2⟩
    apply lt_of_le_of_ne (hd.admissible.2 u h)
    exact fun hh => hu.2.not_ge (hl (show u ∈ S from ⟨h,hh⟩))
  have h₀ : 0 < x := hx.1.lt_of_ne (by
    intro h
    subst x
    exact (initial_slack H hd.full (Bridge.pos H) hd.terminal hd.admissible).ne he)
  have h₁ : x < 1 := hx.2.lt_of_ne (by intro h; subst x; exact no_final H hd hs)
  have hr := Real.coe_toNNReal x hx.1
  refine ⟨x.toNNReal,⟨Real.toNNReal_pos.2 h₀,NNReal.coe_lt_coe.1 ?_,?_,?_⟩,?_⟩
  · rwa [hr,NNReal.coe_one]
  · rwa [hr]
  · rwa [hr]
  intro q hq
  have h : (q:ℝ) ∈ S := ⟨⟨q.coe_nonneg,(NNReal.coe_le_coe.2 hq.lt.le)⟩,hq.eq⟩
  apply NNReal.eq
  rw [hr]
  exact le_antisymm (le_of_not_gt fun hh => (hq.before x ⟨hx.1,hh⟩).ne he) (hl h)

end RegularCapacity.Smoothing
end
