import RegularCapacity.Bridge.Mirror

/-!
# Concavity of remaining row error at equal adjacent intervals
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

theorem predict_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : Past E) (r : ℝ) (x y : E) : F.predict r (x-y) = F.predict r x-F.predict r y :=
  map_sub _ _ _

theorem reflection_bound {W : Lp ℝ 2 μ} (h : s ≤ r) (ht : r ≤ t)
    (he : (r:ℝ)-s = (t:ℝ)-r)
    (hw : AEStronglyMeasurable[sees (ends H s t)] W μ) :
    ‖(filtration H).predict r W - (filtration H).predict s W‖^2 ≤
      ‖W - (filtration H).predict r W‖^2 := by
  let F := filtration H
  let U := F.predict r W
  obtain ⟨V,hv,hq⟩ := reflected H h ht he hw (front H h ht hw)
  have h₁ := best F s U (F.predict r V) (back H h ht hv)
  unfold Past.residual at h₁
  rw [show F.predict s U = F.predict s W from tower F (NNReal.coe_le_coe.2 h) W] at h₁
  have h₂ : ‖U-F.predict r V‖ ≤ ‖W-V‖ := by
    change ‖F.predict r W - F.predict r V‖ ≤ _
    rw [← predict_sub]
    exact predict_norm _ _ _
  rw [hq]
  exact pow_le_pow_left₀ (norm_nonneg _) (h₁.trans h₂) 2

theorem midpoint (h : s ≤ r) (ht : r ≤ t) (h₁ : t ≤ 1)
    (he : (r:ℝ)-s = (t:ℝ)-r)
    (hd : Optimum (natural H) (endpoint H) P D)
    (hs : SlackOn (natural H) (endpoint H) P D (Ioo (s:ℝ) (t:ℝ))) :
    ‖(filtration H).residual s D‖^2+‖(filtration H).residual t D‖^2 ≤
      2*‖(filtration H).residual r D‖^2 := by
  have hw := end_predictor H (h.trans ht) h₁ hd hs
  have hb := reflection_bound H h ht he hw
  have hsr := NNReal.coe_le_coe.2 h
  have hrt := NNReal.coe_le_coe.2 ht
  change ‖(filtration H).predict r ((filtration H).predict t D) -
    (filtration H).predict s ((filtration H).predict t D)‖^2 ≤
    ‖(filtration H).predict t D - (filtration H).predict r ((filtration H).predict t D)‖^2 at hb
  rw [tower _ hrt,tower _ (hsr.trans hrt),step_energy _ hsr,step_energy _ hrt] at hb
  linarith only [hb]

end RegularCapacity.Bridge
end
