import RegularCapacity.Positive.Increments
import RegularCapacity.Projection.Conditional

/-!
# Prediction of one correction increment

The filtration only has to reveal past Brownian evaluations. A
known increment has zero residual. For an unknown increment use the
deterministic level as a predictor.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Positive

open MeasureTheory Set Filter Topology
open Projection ProbabilityTheory
open scoped InnerProductSpace

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem residual_add (F : Past H) (r : ℝ) (x y : H) :
    F.residual r (x+y) = F.residual r x + F.residual r y := by
  simp only [Past.residual,Past.predict,map_add]
  abel

theorem best (F : Past H) (r : ℝ) (x y : H) (hy : y ∈ F.space r) :
    ‖F.residual r x‖ ≤ ‖x-y‖ := by
  have h := ((F.space r).mem_orthogonal _).mp (F.orthogonal r x) _ hy
  have he := (le_abs_self _).trans (abs_real_inner_le_norm (x-y) (F.residual r x))
  rw [inner_sub_left,F.residual_inner,h,sub_zero,sq] at he
  rcases (norm_nonneg (F.residual r x)).eq_or_lt with hz|hz
  · rw [← hz]; positivity
  exact le_of_mul_le_mul_right he hz
end

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {F : Information Ω} {B : NNReal → Ω → ℝ}

def Reveals (μ : Measure Ω) (F : Information Ω) (B : NNReal → Ω → ℝ) : Prop :=
  ∀ (r : ℝ) (t : NNReal), (t:ℝ) ≤ r → AEStronglyMeasurable[F.sigma r] (B t) μ

theorem step_bound (H : IsPreBrownianReal B μ) {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    ‖step H δ n‖ ≤ level n/δ+δ^2*(4*width n) := by
  have hc : ‖Lp.const 2 μ (level n/δ)‖ = level n/δ := by
    rw [Lp.norm_const _ _ _ (by norm_num),Real.norm_eq_abs,abs_of_pos (div_pos (level_pos n) hδ)]
    simp [Measure.real]
  exact (norm_le_norm_sub_add (step H δ n) (Lp.const 2 μ (level n/δ))).trans
    (by rw [hc,add_comm]; exact add_le_add le_rfl (step_sub H hδ n))

theorem known (H : IsPreBrownianReal B μ) (hf : Reveals μ F B)
    (δ : ℝ) (n : ℕ) {r : ℝ} (hr : instant (n+1) ≤ r) :
    (F.past μ).residual r (step H δ n) = 0 := by
  have hi := (hf r (clock (n+1)) hr).sub (hf r (clock n) ((ordered n).trans hr))
  have hp : AEStronglyMeasurable[F.sigma r] (pay B δ n) μ := by
    obtain ⟨g,hg,he⟩ := hi
    let _ : MeasurableSpace Ω := F.sigma r
    refine ⟨_,(stronglyMeasurable_const (b := level n/δ)).sup hg.neg,?_⟩
    filter_upwards [he] with ω hω
    exact congrArg (fun x : ℝ => max (level n/δ) (-x)) hω
  have hm : step H δ n ∈ (F.past μ).space r :=
    mem_lpMeas_iff_aestronglyMeasurable.mpr (hp.congr (step_ae H δ n).symm)
  rw [Past.residual,Past.predict,Submodule.starProjection_eq_self_iff.mpr hm,sub_self]

theorem residual_step (H : IsPreBrownianReal B μ) (F : Information Ω) {δ : ℝ} (hδ : 0 < δ) (n : ℕ) (r : ℝ) :
    ‖(F.past μ).residual r (step H δ n)‖ ≤ δ^2*(4*width n) := by
  apply le_trans _ (step_sub H hδ n)
  apply best
  exact mem_lpMeas_iff_aestronglyMeasurable.mpr
    (aestronglyMeasurable_const.congr (Lp.coeFn_const 2 μ (level n/δ)).symm)
end RegularCapacity.Positive
end
