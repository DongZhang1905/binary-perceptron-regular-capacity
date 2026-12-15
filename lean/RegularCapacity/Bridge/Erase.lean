import RegularCapacity.Bridge.Rigidity
import RegularCapacity.Bridge.Reduction

/-!
# A conditional-expectation criterion for removing unused observations
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Bridge

open MeasureTheory Filter Topology Set
open Columns Projection Remaining ProbabilityTheory RegularCapacity.Positive
variable {Ω : Type*} {G : MeasurableSpace Ω} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {B : NNReal → Ω → ℝ} {F : Information Ω} {Z D W : Lp ℝ 2 μ}
variable {a δ θ : ℝ} {P : Columns.Path}
open Tightness

def snapshot (h : G ≤ m) : Information Ω where
  sigma _ := G
  mono := monotone_const
  le _ := h

variable {S : Set ℝ}

theorem snapshot_terminal (h : G ≤ m) (hz : AEStronglyMeasurable[G] Z μ)
    (hd : ∀ᵐ ω ∂μ, 0 ≤ Z ω+D ω) :
    ∀ᵐ ω ∂μ, 0 ≤ Z ω+((snapshot h).past μ).predict 0 D ω := by
  have hi := (Lp.memLp Z).integrable (by norm_num)
  have hj := (Lp.memLp D).integrable (by norm_num)
  have h₀ : 0 ≤ᵐ[μ] (⇑Z+⇑D) := hd
  filter_upwards [condExp_nonneg (m := G) h₀,condExp_of_aestronglyMeasurable' h hz hi,
    condExp_add hi hj G,(snapshot h).prediction 0 D] with ω ht hw ha he
  rw [ha,Pi.add_apply,hw] at ht
  rw [he]
  exact ht

theorem erase (H : IsPreBrownianReal B μ) (hf : Reveals μ F B) (hz : ⇑Z =ᵐ[μ] B 1)
    (hd : Optimum F Z P D) (hs : SlackOn F Z P D S) (h : G ≤ m)
    (hZ : AEStronglyMeasurable[G] Z μ)
    (preserved : ∀ r ∈ Icc (0:ℝ) 1, r ∉ S → ∀ W : Lp ℝ 2 μ,
      AEStronglyMeasurable[G] W μ → AEStronglyMeasurable[G] (μ[W | F.sigma r]) μ) :
    AEStronglyMeasurable[G] D μ := by
  let K := (snapshot h).past μ
  let W := K.predict 0 D
  have hw : AEStronglyMeasurable[G] W μ :=
    mem_lpMeas_iff_aestronglyMeasurable.mp (predict_mem K 0 D)
  have he : D = W := by
    apply rigidity H hf hz hd hs (snapshot_terminal h hZ hd.terminal) (predict_norm K 0 D)
    intro r hr hr'
    apply projection_residual (F.past μ) K
    exact mem_lpMeas_iff_aestronglyMeasurable.2
      ((preserved r hr hr' W hw).congr (F.prediction r W).symm)
  exact hw.congr (EventuallyEq.of_eq (congrArg (fun x : Lp ℝ 2 μ => ⇑x) he.symm))

end RegularCapacity.Bridge
end
