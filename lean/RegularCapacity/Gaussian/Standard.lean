import RegularCapacity.Smoothing.Normal
import RegularCapacity.Spectral.DeletedTails
import RegularCapacity.Vendor.SLT.HansonWright

/-!
# Independent standard normal coordinates and the hypothesis used by SLT
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Gaussian

open MeasureTheory Filter Topology Set
open ProbabilityTheory Matrix Spectral
open Smoothing (normal)
open scoped Real
variable {ι κ Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {n K R ε : ℝ} {d : ℕ}

structure Standard (μ : Measure Ω) (X : ι → Ω → ℝ) : Prop where
  law : ∀ i, HasLaw (X i) normal μ
  indep : iIndepFun X μ

namespace Standard
variable {X : ι → Ω → ℝ} (h : Standard μ X)
include h

theorem precomp {e : κ → ι} (he : Function.Injective e) :
    Standard μ (fun j => X (e j)) :=
  ⟨fun j => h.law (e j),h.indep.precomp he⟩

theorem subgaussian (i : ι) : HasSubgaussianMGF (X i) 1 μ := by
  have hi : HasSubgaussianMGF id 1 (μ.map (X i)) := by
    rw [(h.law i).map_eq]
    exact HansonWright.hasSubgaussianMGF_id_gaussianReal_zero_one
  exact HasSubgaussianMGF.of_map (X := id) (Y := X i) (h.law i).aemeasurable hi

theorem mean (i : ι) : (∫ ω, X i ω ∂μ) = 0 :=
  (h.law i).integral_eq.trans Smoothing.zero

theorem mem (i : ι) : MemLp (X i) 2 μ := (h.law i).hasGaussianLaw.memLp_two

theorem integrable (i j : ι) : Integrable (fun ω => X i ω*X j ω) μ :=
  (h.mem i).integrable_mul (h.mem j)

theorem cross [DecidableEq ι] (i j : ι) :
    (∫ ω, X i ω*X j ω ∂μ) = if i = j then 1 else 0 := by
  split
  · subst j
    simpa only [sq,NNReal.coe_one] using Positive.gauss_square (h.law i)
  next hne =>
    have hi := (h.indep.indepFun hne).integral_mul_eq_mul_integral
      (h.mem i).aestronglyMeasurable (h.mem j).aestronglyMeasurable
    rw [h.mean,zero_mul] at hi
    exact hi
end Standard

end RegularCapacity.Gaussian
end
