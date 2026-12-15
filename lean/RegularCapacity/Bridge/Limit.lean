import RegularCapacity.Bridge.Orthogonal
import Mathlib.Probability.Martingale.Convergence

/-!
# Strong convergence of predictions on increasing observation grids
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Bridge

open MeasureTheory Filter Topology Set
open Projection

theorem ordered_distance {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : Past E) (D : E) {s t : ℝ} (h : s ≤ t) :
    dist (F.predict t D) (F.predict s D) =
      Real.sqrt (‖F.residual s D‖^2-‖F.residual t D‖^2) := by
  rw [dist_eq_norm, ← step_energy F h,Real.sqrt_sq (norm_nonneg _)]

theorem prediction_cauchy {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : Past E) (D : E) {u : ℕ → ℝ} (hu : Monotone u) :
    CauchySeq (fun n => F.predict (u n) D) := by
  let b := fun n => ‖F.residual (u n) D‖^2
  have hb : Antitone b := fun _ _ h => decreasing _ (hu h) _
  have hl : BddBelow (range b) := ⟨0,by rintro _ ⟨n,rfl⟩; exact sq_nonneg _⟩
  apply cauchySeq_of_le_tendsto_0 (fun n => Real.sqrt (b n - ⨅ i, b i))
  · intro n m N hn hm
    rcases le_total n m with he|he
    · rw [dist_comm,ordered_distance F D (hu he)]
      exact Real.sqrt_le_sqrt (sub_le_sub (hb hn) (ciInf_le hl m))
    rw [ordered_distance F D (hu he)]
    exact Real.sqrt_le_sqrt (sub_le_sub (hb hm) (ciInf_le hl n))
  simpa using ((tendsto_atTop_ciInf hb hl).sub
    (tendsto_const_nhds (x := ⨅ i, b i))).sqrt

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
variable (F : Information Ω) {u : ℕ → ℝ}

theorem prediction_limit (D : Lp ℝ 2 μ) (hu : Monotone u) :
    ∃ W : Lp ℝ 2 μ, Tendsto (fun n => (F.past μ).predict (u n) D) atTop (𝓝 W) ∧
      ⇑W =ᵐ[μ] μ[D | ⨆ n, F.sigma (u n)] := by
  obtain ⟨W,hw⟩ := cauchySeq_tendsto_of_complete (prediction_cauchy (F.past μ) D hu)
  refine ⟨W,hw,?_⟩
  let G : Filtration ℕ m := ⟨fun n => F.sigma (u n),F.mono.comp hu,fun _ => F.le _⟩
  have hg := tendstoInMeasure_of_tendsto_ae
    (fun n => (stronglyMeasurable_condExp.mono (G.le n)).aestronglyMeasurable)
    (tendsto_ae_condExp (μ := μ) (ℱ := G) D)
  exact tendstoInMeasure_ae_unique
    ((tendstoInMeasure_of_tendsto_Lp hw).congr (fun n => F.prediction (u n) D) EventuallyEq.rfl) hg

end RegularCapacity.Bridge
end
