import RegularCapacity.HeatSpace.Matrix
import RegularCapacity.Bridge.Product

/-!
# Measurability of the smoothed directional energy along continuous paths
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.HeatSpace

open MeasureTheory Filter Topology Set
open ProbabilityTheory Obstruction Matrix
open scoped RealInnerProductSpace Real
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {n L c : ℝ} {F : Matrix ι κ ℝ → κ → ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {D : Ω → Matrix ι κ ℝ}

theorem entry (hF : LipschitzOutput n L F) {c : ℝ → ℝ} (hc : Continuous c)
    {X : ℝ → Matrix ι κ ℝ} (hx : Continuous X) (j : κ) (i : ι × κ) :
    Measurable (fun t => V n F (c t) (X t) j i) := by
  let p (w : ℝ × Space ι κ) := (w.2 i / c w.1) * sample n F (c w.1) (X w.1) j w.2
  have hu : Continuous (fun w : ℝ × Space ι κ => unflatten w.2.ofLp) :=
    unflat_cont.comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)
  have hs : Continuous (fun w : ℝ × Space ι κ => sample n F (c w.1) (X w.1) j w.2) :=
    (raw_continuous hF j).comp ((hx.comp continuous_fst).add ((hc.comp continuous_fst).smul hu))
  have hm : Measurable p :=
    (((PiLp.continuous_apply 2 _ i).comp continuous_snd).measurable.div
      (hc.comp continuous_fst).measurable).mul hs.measurable
  exact Bridge.meas_marginal (stdGaussian _) hm

theorem power (hF : LipschitzOutput n L F) {c : ℝ → ℝ} (hc : Continuous c)
    {X : ℝ → Matrix ι κ ℝ} (hx : Continuous X) (y : κ → ℝ) :
    Measurable (fun t => Spectral.energy ((V n F (c t) (X t))ᵀ *ᵥ y)) := by
  unfold Spectral.energy Matrix.mulVec dotProduct
  exact Finset.measurable_fun_sum _ fun i _ =>
    (Finset.measurable_fun_sum _ fun j _ => (entry hF hc hx j i).mul measurable_const).pow_const _

end RegularCapacity.HeatSpace
end
