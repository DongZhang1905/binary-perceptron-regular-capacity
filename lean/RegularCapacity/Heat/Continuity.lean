import RegularCapacity.Heat.Regular

/-!
# Continuous Gaussian convolution with a measurable payoff
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Heat

open MeasureTheory Filter Topology Set
open ProbabilityTheory
open scoped Real
variable {t x y d L z u : ℝ} {f : ℝ → ℝ}
variable {p p' : ℝ → ℝ → ℝ → ℝ}

def conv (p : ℝ → ℝ → ℝ → ℝ) (f : ℝ → ℝ) (t x : ℝ) := ∫ y, p t x y*f y

theorem neighborhood (ht : 0 < t) (x : ℝ) :
    ∃ d L, 0 < d ∧ 0 < L ∧ ∀ᶠ z in 𝓝 (t,x), d ≤ z.1 ∧ z.1 ≤ L ∧ |z.2| ≤ L := by
  let L := t+|x|+1
  have hx : |x| < L := by unfold L; linarith
  have hl : t < L := by unfold L; linarith [abs_nonneg x]
  have hp : Tendsto (fun z : ℝ × ℝ => z.1) (𝓝 (t,x)) (𝓝 t) := continuous_fst.tendsto _
  have hq : Tendsto (fun z : ℝ × ℝ => |z.2|) (𝓝 (t,x)) (𝓝 |x|) := continuous_snd.abs.tendsto _
  refine ⟨t/2,L,half_pos ht,ht.trans hl,?_⟩
  filter_upwards [hp.eventually_const_lt (half_lt_self ht),hp.eventually_lt_const hl,
    hq.eventually_lt_const hx] with z a b c
  exact ⟨a.le,b.le,c.le⟩

theorem integrable (hp : Regular p) (hf : Growth f) (ht : 0 < t) (x : ℝ) :
    Integrable (fun y => p t x y*f y) := by
  obtain ⟨C,_,hC⟩ := hf.bound
  obtain ⟨d,L,hd,hL,h⟩ := neighborhood ht x
  obtain ⟨h₁,h₂,h₃⟩ := h.self_of_nhds
  exact (bound_integrable hL C).mono' ((hp.measurable _ _).mul hf.measurable).aestronglyMeasurable
    (Eventually.of_forall (times hp.dominates hC hd h₁ h₂ h₃))

theorem continuous (hp : Regular p) (hf : Growth f) (ht : 0 < t) (x : ℝ) :
    ContinuousAt (fun z : ℝ × ℝ => conv p f z.1 z.2) (t,x) := by
  obtain ⟨C,_,hC⟩ := hf.bound
  obtain ⟨d,L,hd,hL,h⟩ := neighborhood ht x
  exact continuousAt_of_dominated
    (F := fun z : ℝ × ℝ => fun y => p z.1 z.2 y*f y)
    (Eventually.of_forall fun z => ((hp.measurable _ _).mul hf.measurable).aestronglyMeasurable)
    (h.mono fun z hz => Eventually.of_forall (times hp.dominates hC hd hz.1 hz.2.1 hz.2.2))
    (bound_integrable hL C) (Eventually.of_forall fun y => (hp.cont _ _ y ht).mul continuousAt_const)

end RegularCapacity.Heat
end
