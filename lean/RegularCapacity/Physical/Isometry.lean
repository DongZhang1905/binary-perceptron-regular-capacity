import RegularCapacity.Physical.Rectangle

/-!
# The stochastic time change and its pointwise rate identity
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

def transport (B : IsFilteredPreBrownian W F μ) (H : IsPreBrownianReal V μ) :
    Integrand H →L[ℝ] Space μ F 1 := (Innovation.fit B).comp (ito H)

theorem inverse (B : IsFilteredPreBrownian W F μ) (g : Space μ F 1) :
    Innovation.fit B (J B g) = g := by
  apply ext_inner_right ℝ
  intro f
  rw [Innovation.inner,Innovation.scalar]

def valid (B : IsFilteredPreBrownian W F μ) (H : IsPreBrownianReal V μ) (C : Warp.Clock) :
    Submodule ℝ (Integrand H) where
  carrier := {k | Pull C k (transport B H k)}
  zero_mem' := by simp only [mem_ofPred_eq,map_zero];exact Pull.zero _ _ _ _
  add_mem' := by
    intro a b ha hb
    simp only [mem_ofPred_eq,map_add]
    exact Pull.add ha hb
  smul_mem' := by
    intro r a ha
    simp only [mem_ofPred_eq,map_smul]
    exact Pull.smul r ha

theorem closed (B : IsFilteredPreBrownian W F μ) (H : IsPreBrownianReal V μ)
    (C : Warp.Clock) : IsClosed (valid B H C : Set (Integrand H)) := by
  refine IsSeqClosed.isClosed ?_
  intro u k hu hk
  exact Pull.limit hk (((transport B H).continuous.tendsto _).comp hk) hu

namespace Aligned
variable (h : Aligned B H C)
include h

theorem basic (hu : u ≤ v) (hv : v ≤ 1) (ha : MeasurableSet[Stochastic.past H u] A) :
    block μ hu hv ha ∈ valid B H C ∧
      J B (transport B H (block μ hu hv ha)) = ito H (block μ hu hv ha) := by
  obtain ⟨g,hg,he⟩ := h.single hu hv ha
  have hk : transport B H (block μ hu hv ha) = g := by
    change Innovation.fit B (ito H _) = g
    rw [← he,inverse]
  change Pull C _ _ ∧ _
  rw [hk]
  exact ⟨hg,he⟩

theorem integral (k : Integrand H) : J B (transport B H k) = ito H k := by
  have he : (J B).comp (transport B H) = ito H := by
    apply ext_rectangleIndicators
    rintro _ ⟨u,v,hu,hv,A,ha,rfl⟩
    exact (h.basic hu hv ha).2
  exact DFunLike.congr_fun he k

theorem all : valid B H C = ⊤ := by
  let S := valid B H C
  let : CompleteSpace S := (closed B H C).completeSpace_coe
  have he : S.starProjection = ContinuousLinearMap.id ℝ (Integrand H) := by
    apply ext_rectangleIndicators
    rintro _ ⟨u,v,hu,hv,A,ha,rfl⟩
    exact Submodule.starProjection_eq_self_iff.mpr (h.basic hu hv ha).1
  exact eq_top_iff.mpr (fun k _ =>
    Submodule.starProjection_eq_self_iff.mp (DFunLike.congr_fun he k))

theorem formula (k : Integrand H) : Pull C k (transport B H k) := by
  change k ∈ valid B H C
  rw [h.all]
  exact Submodule.mem_top

theorem rate (k : Integrand H) :
    ∀ᵐ t ∂timeMeasure, Leaf.rate (transport B H k) t =
      C.d t * Carry.density H k (C.time t) := (h.formula k).rate
end Aligned

end RegularCapacity.Physical
end
