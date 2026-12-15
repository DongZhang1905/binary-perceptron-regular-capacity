import RegularCapacity.Bridge.LeftLimit
import RegularCapacity.Bridge.RightLimit

/-!
# The actual remaining row cost on the Brownian filtration
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Bridge

open MeasureTheory Filter Topology Set
open ProbabilityTheory Projection RegularCapacity.Positive
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}
variable {B : NNReal → Ω → ℝ}
open Brownian Tightness
variable (H : IsPreBrownianReal B μ) {s t r : NNReal}
variable [IsProbabilityMeasure μ] {P : Columns.Path} {D : Lp ℝ 2 μ}
open Remaining

def row (H : IsPreBrownianReal B μ) (D : Lp ℝ 2 μ) (x : ℝ) :=
  threshold (natural H) (endpoint H) * ‖(filtration H).residual x D‖^2

theorem pos : 0 < threshold (natural H) (endpoint H) :=
  (greatest H (revealed H) (endpoint_ae H)).1.1

theorem antitone (D : Lp ℝ 2 μ) : Antitone (row H D) :=
  fun _ _ h => mul_le_mul_of_nonneg_left (decreasing (filtration H) h D) (pos H).le

theorem open_midpoint (hd : Optimum (natural H) (endpoint H) P D) :
    OpenMidpoint (row H D) (capacityAt P.h) := by
  intro x z hx hxz hz hs
  have hz₀ := hx.trans hxz.le
  have hy : 0 ≤ (x+z)/2 := by linarith
  have ex := Real.coe_toNNReal x hx
  have ez := Real.coe_toNNReal z hz₀
  have ey := Real.coe_toNNReal _ hy
  have hs' : SlackOn (natural H) (endpoint H) P D
      (Ioo (x.toNNReal:ℝ) (z.toNNReal:ℝ)) := by rwa [ex,ez]
  have h := midpoint H (s := x.toNNReal) (t := z.toNNReal) (r := ((x+z)/2).toNNReal)
    (NNReal.coe_le_coe.1 (by rw [ex,ey];linarith))
    (NNReal.coe_le_coe.1 (by rw [ey,ez];linarith))
    (NNReal.coe_le_coe.1 (by rw [ez,NNReal.coe_one];exact hz))
    (by rw [ex,ey,ez];ring) hd hs'
  rw [ex,ey,ez] at h
  unfold row
  linarith only [mul_le_mul_of_nonneg_left h (pos H).le]

theorem left_eq (D : Lp ℝ 2 μ) {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) :
    Function.leftLim (row H D) x = row H D x := by
  obtain ⟨u,hu,hh,hl⟩ := exists_seq_strictMono_tendsto' hx.1
  have he := Real.coe_toNNReal _ hx.1.le
  have h₁ := left_predict H (t := x.toNNReal) hu.monotone (fun n => (hh n).1.le)
    (by rwa [he]) (NNReal.coe_le_coe.1 (by rw [he,NNReal.coe_one]; exact hx.2)) D
  rw [he] at h₁
  have hg : Tendsto u atTop (𝓝[<] x) := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    hl (Eventually.of_forall fun n => (hh n).2)
  exact tendsto_nhds_unique (((antitone H D).tendsto_leftLim x).comp hg)
    (tendsto_const_nhds.mul (((tendsto_const_nhds (x := D)).sub h₁).norm.pow 2))

theorem continuous (hd : Optimum (natural H) (endpoint H) P D) :
    ContinuousOn (row H D) (Icc 0 1) := by
  have ha := antitone H D
  intro x hx
  have hr : x < 1 → Function.rightLim (row H D) x = row H D x :=
    fun hx₁ => right_eq ha (capacity_continuous P) (open_midpoint H hd) ⟨hx.1,hx₁⟩
      (hd.admissible.2 x hx)
  rcases hx.1.eq_or_lt with he|hp
  · subst x
    have h := ha.tendsto_rightLim 0
    rw [hr zero_lt_one] at h
    exact (continuousWithinAt_Ioi_iff_Ici.mp h).mono Icc_subset_Ici_self
  have hl := left_eq H D ⟨hp,hx.2⟩
  rcases hx.2.eq_or_lt with he|hx₁
  · subst x
    have h := ha.tendsto_leftLim 1
    rw [hl] at h
    exact (continuousWithinAt_Iio_iff_Iic.mp h).mono Icc_subset_Iic_self
  exact (ha.continuousAt_iff_leftLim_eq_rightLim.2 (hl.trans (hr hx₁).symm)).continuousWithinAt

end RegularCapacity.Bridge
end
