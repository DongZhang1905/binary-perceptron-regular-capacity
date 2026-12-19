import RegularCapacity.Response.Covariance

/-!
# A past event times a Brownian increment is orthogonal to everything revealed earlier
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Innovation

open MeasureTheory Filter Topology Set
open ProbabilityTheory Projection RegularCapacity.Positive Brownian
open scoped InnerProductSpace
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {B : NNReal → Ω → ℝ} (H : IsPreBrownianReal B μ)
variable {D W : Lp ℝ 2 μ} {P : Columns.Path} {s t : NNReal}
open Bridge

structure Local (H : IsPreBrownianReal B μ) (s t : NNReal) (W : Lp ℝ 2 μ) : Prop where
  known : W ∈ (filtration H).space t
  centered : (filtration H).predict s W = 0

variable {A : Set Ω} {a b : NNReal}

theorem local_of_block (hs : s ≤ t) (ha : MeasurableSet[info H s] A)
    (hw : ⇑W =ᵐ[μ] A.indicator (delta H s t)) : Local H s t W := by
  constructor
  · have h : Measurable[info H t] (A.indicator (delta H s t)) :=
      (delta_known H hs le_rfl).indicator (info_mono H hs _ ha)
    exact mem_lpMeas_iff_aestronglyMeasurable.mpr (h.stronglyMeasurable.aestronglyMeasurable.congr hw.symm)
  apply Lp.ext
  refine ((RegularCapacity.Positive.natural H).prediction s W).trans ((condExp_congr_ae hw).trans ?_)
  have hi : Integrable (delta H s t) μ :=
    (Brownian.motion H).integrable_eval t |>.sub ((Brownian.motion H).integrable_eval s)
  refine (condExp_indicator hi ha).trans (.trans ?_ (Lp.coeFn_zero ℝ 2 μ).symm)
  filter_upwards [expect_increment H hs] with ω he
  by_cases h : ω ∈ A
  · rw [indicator_of_mem h]; exact he
  exact indicator_of_notMem h _

variable {H}
omit [IsProbabilityMeasure μ]

theorem Local.earlier (h : Local H s t W) (ha : a ≤ s) (D : Lp ℝ 2 μ) :
    ⟪(filtration H).predict a D,W⟫_ℝ = 0 := by
  have hz := (((filtration H).space s).mem_orthogonal _).mp
    ((filtration H).orthogonal s W) _
    ((filtration H).increasing (NNReal.coe_le_coe.mpr ha) (predict_mem _ _ D))
  rwa [Past.residual,h.centered,sub_zero] at hz

theorem Local.later (h : Local H s t W) (hb : t ≤ b) (D : Lp ℝ 2 μ) :
    ⟪(filtration H).predict b D,W⟫_ℝ = ⟪D,W⟫_ℝ := by
  have hz := (((filtration H).space b).mem_orthogonal _).mp
    ((filtration H).orthogonal b D) _
    ((filtration H).increasing (NNReal.coe_le_coe.mpr hb) h.known)
  rw [real_inner_comm,Past.residual,inner_sub_left] at hz
  exact (sub_eq_zero.mp hz).symm

theorem Local.between (h : Local H s t W) (ha : a ≤ s) (hb : t ≤ b) (D : Lp ℝ 2 μ) :
    ⟪(filtration H).predict b D-(filtration H).predict a D,W⟫_ℝ = ⟪D,W⟫_ℝ := by
  rw [inner_sub_left,h.earlier ha,h.later hb,sub_zero]

end RegularCapacity.Innovation
end
