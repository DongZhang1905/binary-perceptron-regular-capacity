import RegularCapacity.Physical.Slice
import MathFin.Probability.Brownian.Ito.Filtered.CommonLocality

/-!
# Preimages of predictable rectangles under a nondecreasing variance clock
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
  {a b : ℝ} {f : Space μ F 1}
open Noise (head)
variable {V : NNReal → Ω → ℝ} {H : IsPreBrownianReal V μ} {B : IsFilteredPreBrownian W F μ}
  {C : Warp.Clock} {D : Lp ℝ 2 μ} {x y : ℝ} {u v : NNReal}
open Stochastic (Integrand ito)
open RegularCapacity.Positive (natural)
open scoped Classical
variable {A E : Set Ω} {g : Space μ F 1} {k : Integrand H}
open MathFin.FilteredIto.CommonLocality

def strip (C : Warp.Clock) (u v : NNReal) : Noise.Space := C.embed (head v - head u)

theorem strip_ae (C : Warp.Clock) (hu : u ≤ v) :
    ⇑(strip C u v) =ᵐ[timeMeasure]
      fun r => √(C.d r) * (Ioc u v).indicator (fun _ => (1:ℝ)) (C.time r).toNNReal := by
  have he : ⇑(head v - head u) =ᵐ[timeMeasure]
      fun r => (Ioc u v).indicator (fun _ => (1:ℝ)) r.toNNReal := by
    filter_upwards [Lp.coeFn_sub (head v) (head u),Noise.head_ae v,Noise.head_ae u,
      ScalarClock.domain] with r hr hv hs hh
    rw [hr,Pi.sub_apply,hv,hs]
    have H (x : NNReal) : r.toNNReal ≤ x ↔ r ≤ x := by
      rw [← NNReal.coe_le_coe,Real.coe_toNNReal _ hh.1]
    have K : u < r.toNNReal ↔ (u:ℝ) < r := by rw [← not_le,H,not_le]
    rcases le_total r (u:ℝ) with h|h
    · have hv' := h.trans (NNReal.coe_le_coe.mpr hu)
      simp [Set.indicator,H,K,h,hv',not_lt.mpr h]
    by_cases ha : r = (u:ℝ)
    · subst r; simp [Set.indicator,hu]
    have hu' := lt_of_le_of_ne h (Ne.symm ha)
    by_cases hh : r ≤ (v:ℝ) <;> simp [Set.indicator,H,K,hh,hu',not_le.mpr hu']
  filter_upwards [C.embed_ae (head v - head u),C.pull he] with r hr hv
  rw [strip,hr,Warp.Clock.rescale]
  rcases (C.nonneg r).eq_or_lt with h|h
  · simp [← h]
  rw [hv h]

theorem location (C : Warp.Clock) (hu : u ≤ 1) :
    ∃ s : NNReal, s ≤ 1 ∧ C.time s = (u:ℝ) := by
  obtain ⟨s,hs,he⟩ := C.onto (show (u:ℝ) ∈ Icc (0:ℝ) 1 from ⟨u.coe_nonneg,hu⟩)
  exact ⟨⟨s,hs.1⟩,hs.2,he⟩

def length (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration NNReal mΩ)
    (C : Warp.Clock) (u v : NNReal) := deterministic μ F (strip C u v)

theorem off (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration NNReal mΩ)
    (hu : u ≤ v) (hs : C.time s = (u:ℝ)) :
    ∀ᵐ z ∂domain μ F 1, z.1 ≤ s → length μ F C u v z = 0 := by
  let : MeasurableSpace (NNReal × Ω) := F.predictable
  filter_upwards [deterministic_ae μ F (strip C u v),
    (axis μ F).quasiMeasurePreserving.ae (strip_ae C hu)] with z hz ht
  intro hh
  have hx : (C.time z.1).toNNReal ≤ u :=
    NNReal.coe_le_coe.mp (by rw [Real.coe_toNNReal _ (C.range _).1,← hs]
                             exact C.monotone (NNReal.coe_le_coe.mpr hh))
  rw [length,hz,ht,indicator_of_notMem (show (C.time z.1).toNNReal ∉ Ioc u v from fun hin => hx.not_gt hin.1),mul_zero]

theorem Aligned.diff (h : Aligned B H C) (hu : u ≤ v) (hv : v ≤ 1) :
    ⇑(J B (length μ F C u v)) =ᵐ[μ] Stochastic.path H v - Stochastic.path H u := by
  rw [length,strip,integrate,← h,map_sub]
  refine (Lp.coeFn_sub _ _).trans ?_
  exact ((Noise.observed H hv).trans (H.mk_ae_eq v).symm).sub
    ((Noise.observed H (hu.trans hv)).trans (H.mk_ae_eq u).symm)

end RegularCapacity.Physical
end

/-!
# Stochastic and pointwise identities on the same predictable block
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
  {a b : ℝ} {f : Space μ F 1}
open Noise (head)
variable {V : NNReal → Ω → ℝ} {H : IsPreBrownianReal V μ} {B : IsFilteredPreBrownian W F μ}
  {C : Warp.Clock} {D : Lp ℝ 2 μ} {x y : ℝ} {u v : NNReal}
open Stochastic (Integrand ito)
open RegularCapacity.Positive (natural)
open scoped Classical
variable {A E : Set Ω} {g : Space μ F 1} {k : Integrand H}
open MathFin.FilteredIto.CommonLocality

def mask (E : Set Ω) := E.indicator (fun _ => (1:ℝ))

omit mΩ in
theorem masked (A : Set Ω) (Y : Ω → ℝ) (ω : Ω) :
    mask A ω * Y ω = A.indicator Y ω := by
  by_cases h : ω ∈ A <;> simp [mask,h]

omit mΩ in
theorem mask_bound (E : Set Ω) (ω : Ω) : |mask E ω| ≤ 1 := by
  by_cases h : ω ∈ E <;> simp [mask,h]

theorem mask_pull (hu : u ≤ v) (hv : v ≤ 1) (ha : MeasurableSet[Stochastic.past H u] A)
    (he : A =ᵐ[μ] E)
    (hg : ⇑g =ᵐ[domain μ F 1] fun z => mask E z.2 * length μ F C u v z) :
    Pull C (block μ hu hv ha) g := by
  have hh := slice (block_eq (μ := μ) hu hv ha)
  filter_upwards [C.pull hh,slice hg,slice (deterministic_ae μ F (strip C u v)),
    strip_ae C hu,ScalarClock.domain] with t ht hn hd hp hm
  have h0 : ∀ᵐ ω ∂μ, g (t.toNNReal,ω) =
      mask E ω * (√(C.d t) * (Ioc u v).indicator (fun _ => (1:ℝ)) (C.time t).toNNReal) := by
    filter_upwards [hn,hd] with ω hx hy
    change g (t.toNNReal,ω) = mask E ω * deterministic μ F (strip C u v) (t.toNNReal,ω) at hx
    simpa only [hy,Real.coe_toNNReal _ hm.1,hp] using hx
  rcases (C.nonneg t).eq_or_lt with hz|hz
  · filter_upwards [h0] with ω hw
    simp [hw,← hz]
  filter_upwards [h0,ht hz,he] with ω hw hx hy
  have hm : ω ∈ A ↔ ω ∈ E := hy
  rw [hw,hx]
  by_cases hω : ω ∈ E <;> by_cases hq : (C.time t).toNNReal ∈ Ioc u v <;>
    simp only [mask,Set.indicator,mem_prod,hm,hω,hq,ite_true,ite_false,
      and_true,and_false,mul_zero,zero_mul,one_mul,mul_one]

theorem Aligned.single (h : Aligned B H C) (hu : u ≤ v) (hv : v ≤ 1)
    (ha : MeasurableSet[Stochastic.past H u] A) :
    ∃ g : Space μ F 1, Pull C (block μ hu hv ha) g ∧ J B g = ito H (block μ hu hv ha) := by
  obtain ⟨s,hs,he⟩ := location C (hu.trans hv)
  obtain ⟨E,hE,hAE⟩ := h.event hs he ha
  have hm : Measurable[F s] (mask E) := measurable_const.indicator hE
  let U := length μ F C u v
  have hx : (fun ω => mask E ω * J B U ω) =ᵐ[μ] ⇑(ito H (block μ hu hv ha)) := by
    refine EventuallyEq.trans ?_ (Stochastic.step_integral H hu hv ha).symm
    filter_upwards [h.diff hu hv,hAE] with ω hw ht
    have hi : ω ∈ A ↔ ω ∈ E := ht
    rw [masked]
    by_cases hh : ω ∈ E
    · rw [indicator_of_mem hh,indicator_of_mem (hi.mpr hh)]
      exact hw
    rw [indicator_of_notMem hh,indicator_of_notMem (mt hi.mp hh)]
  obtain ⟨g,hg,hg'⟩ := itoIntegralCLMT_smul_of_memLp B 1 s B.measurable_eval (mask E) hm
    U (off μ F hu he) ((Lp.memLp _).ae_eq hx.symm)
  exact ⟨g,mask_pull hu hv ha hAE hg,Lp.ext (hg'.trans hx)⟩

end RegularCapacity.Physical
end
