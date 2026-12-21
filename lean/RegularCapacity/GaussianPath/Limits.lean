import RegularCapacity.GaussianPath.Martingale
import RegularCapacity.GaussianPath.Reduction
import RegularCapacity.Obstruction.Terminal

/-!
# The terminal energy and mean negative part on Gaussian output paths
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open ProbabilityTheory Obstruction Matrix Spectral Remaining Projection
open scoped Real
universe u v f
variable {S : Type f} [MeasurableSpace S] {μ₀ : Measure S}
variable {F : Information S} {Z : Lp ℝ 2 μ₀} {a : ℝ}
variable {X : ℕ → Experiment.{u}}

def square (e : Experiment.{u}) (w : Sample e) := energy (output e 1 w) / e.n
def deficit (e : Experiment.{u}) (w : Sample e) :=
  violation e.m (Y e 1 w *ᵥ output e 1 w)

theorem square_one (ω : ∀ i, Sample (X i))
    (hc : Tendsto (fun i => price (X i) (ω i)) atTop (𝓝 0)) :
    Tendsto (fun i => square (X i) (ω i)) atTop (𝓝 1) := by
  have ht := hc.const_mul 2
  rw [mul_zero] at ht
  apply tendsto_iff_norm_sub_tendsto_zero.2
  apply squeeze_zero (fun _ => norm_nonneg _) _ ht
  intro i
  rw [Real.norm_eq_abs,square,terminal]
  exact square_deficit (X i).m_pos (X i).n_pos (X i).card_n _ _ (cube _)

theorem deficit_zero (ha : 0 < a) (hr : Regime Gaussian.design a X)
    (ω : ∀ i, Sample (X i)) {K : ℝ} (hk : 0 ≤ K)
    (hb : ∀ᶠ i in atTop, Bound (Y (X i) 1 (ω i)) K)
    (hc : Tendsto (fun i => price (X i) (ω i)) atTop (𝓝 0)) :
    Tendsto (fun i => deficit (X i) (ω i)) atTop (𝓝 0) := by
  have ht := (((hr.aspect.inv₀ ha.ne').sqrt.const_mul √K).const_add 1).mul hc
  rw [mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun i => violation_nonneg (X i).m_pos _) ?_ ht
  filter_upwards [hb] with i hi
  dsimp only [Experiment.aspect]
  rw [inv_div,Real.sqrt_div (X i).n_pos.le,← mul_div_assoc,deficit,terminal]
  exact row_deficit (X i).m_pos (X i).n_pos (X i).card_m hi hk _

theorem cap_events (hr : Regime Gaussian.design a X) :
    ∃ K ≥ 0, ∃ G, HighProbability (fun i => law (X i)) G ∧
      ∀ᶠ i in atTop, ∀ w ∈ G i, Bound (Y (X i) 1 w) K := by
  let R := max 1 (a+1)
  let K := Gordon.ceiling R 1
  have hr₁ : 1 ≤ R := le_max_left _ _
  have haR : a < R := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  have ht : Tendsto (fun i => risk (law (X i)) (fun w => Bound (Y (X i) 1 w) K)) atTop
      (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ => risk_nonneg) ?_
      ((Gaussian.tail_limit zero_lt_one).comp hr.grows)
    filter_upwards [hr.aspect.eventually (gt_mem_nhds haR)] with i hi
    have he : Gaussian.Entries (law (X i)) (Y (X i) 1) (X i).n :=
      Motion.endpoint_entries Canonical.observations (X i).n_pos
    refine he.sub.operator (X i).n_pos (zero_lt_one.trans_le hr₁) zero_lt_one zero_lt_one
      ?_ ?_ (le_max_right _ _)
    · rw [(X i).card_m]
      exact (div_le_iff₀ (X i).n_pos).mp hi.le
    · rw [(X i).card_n]
      exact le_mul_of_one_le_left (X i).n_pos.le hr₁
  obtain ⟨G,hG,h⟩ := diagonal_events
    (P := fun _ i w => Bound (Y (X i) 1 w) K) (μ := fun i => law (X i)) (fun _ => ht)
  exact ⟨K,(zero_le_one.trans hr₁).trans (le_max_left _ _),G,hG,h 0⟩

end RegularCapacity.GaussianPath
end
