import RegularCapacity.Warp.Measure

/-!
# Recovering the instantaneous first moment from an interval test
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

theorem reflect {R : ℝ → Prop} (hm : MeasurableSet {r | R r})
    (h : ∀ᵐ t ∂timeMeasure, 0 < C.d t → R (C.time t)) : ∀ᵐ r ∂timeMeasure, R r := by
  have hh := C.map
  rw [← hh.map_eq,ae_map_iff hh.measurable.aemeasurable hm,
    ae_withDensity_iff C.measurable.ennreal_ofReal]
  exact h.mono fun t ht hn => ht (ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hn))

theorem root_mem : MemLp (fun r => √(C.d r)) 2 timeMeasure := by
  apply (memLp_two_iff_integrable_sq C.measurable.sqrt.aestronglyMeasurable).mpr
  simp_rw [Real.sq_sqrt (C.nonneg _)]
  exact C.integrable

theorem embed_head (s : ℝ) :
    ⇑(C.embed (head (C.time s))) =ᵐ[timeMeasure] (Iic s).indicator (fun r => √(C.d r)) := by
  filter_upwards [C.embed_ae (head (C.time s)),C.pull (Noise.head_ae (C.time s)),
    C.sides s] with t ht he hv
  rw [ht,rescale]
  rcases (C.nonneg t).eq_or_lt with h|h
  · simp [Set.indicator,← h]
  rw [he h]
  by_cases hu : t ≤ s <;> simp [Set.indicator,hv h,hu]

theorem inner_head (u : Space) (t : ℝ) :
    ⟪u,C.embed (head (C.time t))⟫_ℝ = ∫ r in Iic t, u r * √(C.d r) ∂timeMeasure := by
  rw [Response.pairing (D := u) .rfl (C.embed_head t),← integral_indicator measurableSet_Iic]
  refine integral_congr_ae (Eventually.of_forall ?_)
  intro r
  by_cases h : r ≤ t <;> simp [h]

theorem reflects_initial {f : Space} (hs : Early s (C.embed f)) :
    Early (C.time s) f := by
  apply C.reflect (R := fun t => C.time s < t → f t = 0)
  · simp only [imp_iff_not_or]
    exact (measurableSet_lt measurable_const measurable_id).compl.union
      (measurableSet_eq_fun (Lp.stronglyMeasurable f).measurable measurable_const)
  filter_upwards [C.embed_ae f,hs] with t ht he
  intro hp hlt
  have hz := he (lt_of_not_ge fun h => hlt.not_ge (C.monotone h))
  rw [ht,rescale] at hz
  exact (mul_eq_zero.mp hz).resolve_left (Real.sqrt_pos.mpr hp).ne'

end Clock

end RegularCapacity.Warp
end

/-!
# The embedding is onto for positive speeds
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

theorem no_kernel (hpos : ∀ᵐ t ∂timeMeasure, 0 < C.d t) {u : Space}
    (h : ∀ f, ⟪u,C.embed f⟫_ℝ = 0) : u = 0 := by
  have hi : Integrable (fun t => u t * √(C.d t)) timeMeasure :=
    (Lp.memLp u).integrable_mul C.root_mem
  have he := Noise.zero_of_initial hi fun t _ => (C.inner_head _ _).symm.trans (h _)
  apply Lp.ext
  filter_upwards [he,hpos,Lp.coeFn_zero ℝ 2 timeMeasure] with t ht hp hz
  rw [hz]
  exact (mul_eq_zero.mp ht).resolve_right (Real.sqrt_pos.mpr hp).ne'

theorem onto_embed (hpos : ∀ᵐ t ∂timeMeasure, 0 < C.d t) :
    Function.Surjective C.embed := by
  intro u
  let L := C.embed.toContinuousLinearMap
  let f := ContinuousLinearMap.adjoint L u
  refine ⟨f,sub_eq_zero.mp (C.no_kernel hpos ?_)⟩
  intro g
  rw [inner_sub_left,C.embed.inner_map_map]
  exact sub_eq_zero.mpr (ContinuousLinearMap.adjoint_inner_left L g u)


end Clock

end RegularCapacity.Warp
end

/-!
# A positive clock preserves the entire observed history
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Warp

open MeasureTheory Filter Topology Set
open ProbabilityTheory ScalarClock
open Stochastic (Integrand ito)
open scoped InnerProductSpace
open MathFin.FilteredIto.CommonPredictable
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : NNReal → Ω → ℝ} (H : IsPreBrownianReal W μ) {s t : ℝ}

open Noise (Space Early head)
variable (C : Clock)

abbrev motion := Noise.valid H C.embed

theorem past_le (ht : t ∈ Icc (0:ℝ) 1) :
    (Bridge.filtration (motion H C)).space (C.time t) ≤ (Bridge.filtration H).space t := by
  apply Noise.past_le H C.embed (C.range t).2 ht
  intro r hr
  apply C.embed_initial
  filter_upwards [Noise.head_early r] with u hu
  exact fun h => hu (hr.2.trans_lt h)

theorem past (hp : ∀ᵐ t ∂timeMeasure, 0 < C.d t) (ht : t ∈ Icc (0:ℝ) 1) :
    (Bridge.filtration (motion H C)).space (C.time t) = (Bridge.filtration H).space t := by
  apply le_antisymm (past_le H C ht)
  apply Noise.past_ge H C.embed ht.2 (C.range t)
  intro r hr
  obtain ⟨u,hu⟩ := C.onto_embed hp (head r)
  refine ⟨u,C.reflects_initial ?_,hu⟩
  rw [hu]
  filter_upwards [Noise.head_early r] with x hx
  exact fun h => hx (hr.2.trans_lt h)

theorem same_projection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A B : Submodule ℝ E} [A.HasOrthogonalProjection] [B.HasOrthogonalProjection]
    (he : A = B) (X : E) : A.starProjection X = B.starProjection X := by
  subst B
  rfl

theorem predict (hp : ∀ᵐ t ∂timeMeasure, 0 < C.d t) (ht : t ∈ Icc (0:ℝ) 1) (X : Lp ℝ 2 μ) :
    (Bridge.filtration (motion H C)).predict (C.time t) X =
    (Bridge.filtration H).predict t X :=
  same_projection (past H C hp ht) X

theorem coord (t : ℝ) :
    Noise.coord (motion H C) (C.time t).toNNReal =
      Noise.integrate H (C.embed (head (C.time t))) := by
  rw [← Noise.initial (motion H C) (C.range t)]
  exact Noise.transform H C.embed _

end RegularCapacity.Warp
end
