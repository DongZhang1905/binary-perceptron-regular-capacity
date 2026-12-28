import RegularCapacity.Leaf.Increment

/-!
# Identifying natural and filtered stochastic integrals on a single branch
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Leaf

open MeasureTheory Filter Topology Set
open ProbabilityTheory Predictable Columns
open MathFin.FilteredIto.CommonPredictable MathFin.FilteredIto.CommonIntegral
open MathFin.FilteredIto.CommonL2 MathFin.FilteredIto.CommonProcessGeneral
open MathFin.ItoIntegralL2 hiding timeMeasure
open scoped InnerProductSpace
open Innovation (J)
open ScalarClock (timeMeasure)
open Smoothing (normal)
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filtration NNReal mΩ} {W : NNReal → Ω → ℝ} {s t : NNReal}
  {a b : ℝ} {f : Space μ F 1}

open Stochastic
open Pulse (Trial Batch)

omit [IsProbabilityMeasure μ] in
theorem driver (H : IsPreBrownianReal W μ) : IsFilteredPreBrownian (path H) (past H) μ :=
  (motionPath H).isFilteredPreBrownian H.measurable_mk

theorem transfer (H : IsPreBrownianReal W μ) : J (driver H) = ito H := by
  apply ext_rectangleIndicators
  rintro _ ⟨s,t,hs,ht,E,hE,rfl⟩
  exact Lp.ext ((Innovation.step (driver H) hs ht hE).trans (step_integral H hs ht hE).symm)

variable (T : Trial μ)

theorem same : J (driver T.valid) T.w = T.X := by rw [transfer,← T.rep]

theorem sign : Sign (driver T.valid) T.w := by rw [Sign,same]; exact T.sign

theorem marginal (ha : 0 ≤ a) : law (driver T.valid) T.w (sign T) a = Weave.marginal T a := by
  let u : NNReal := ⟨a,ha⟩
  have he : ⇑(T.state a) =ᵐ[μ] state (driver T.valid) T.w a.toNNReal := by
    rw [state,same,show a.toNNReal = u by exact NNReal.eq (Real.coe_toNNReal _ ha)]
    exact predict_eq T.valid u T.X
  have hh : (law (driver T.valid) T.w (sign T) a).μ = (Weave.marginal T a).μ :=
    Measure.map_congr he.symm
  exact Mesh.law_eq fun φ _ => by rw [Law.eval,Law.eval,hh]

theorem branch (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    Mesh.Edge (Weave.marginal T a) (Weave.marginal T b)
      |Subpath.score (⇑T.speed) a b| := by
  have he : Subpath.score (⇑T.speed) a b = Subpath.score (mean T.w) a b := by
    unfold Subpath.score
    have hu : ⇑T.speed =ᵐ[timeMeasure] mean T.w := Pulse.first_ae T.valid T.w
    rw [integral_congr_ae (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc ha hb) le_rfl) hu)]
  rw [he,← marginal T ha,← marginal T (ha.trans hab.le)]
  exact edge _ _ _ ha hab hb

end RegularCapacity.Leaf
end

/-!
# Projection for a uniform seed with branch-dependent Brownian drivers
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Leaf

open MeasureTheory Filter Topology Set
open ProbabilityTheory Predictable Columns
open MathFin.FilteredIto.CommonPredictable MathFin.FilteredIto.CommonIntegral
open MathFin.FilteredIto.CommonL2 MathFin.FilteredIto.CommonProcessGeneral
open MathFin.ItoIntegralL2 hiding timeMeasure
open scoped InnerProductSpace
open Innovation (J)
open ScalarClock (timeMeasure)
open Smoothing (normal)
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filtration NNReal mΩ} {W : NNReal → Ω → ℝ} {s t : NNReal}
  {a b : ℝ} {f : Space μ F 1}

open Pulse (Batch)
open Slide (avg)
open Weave (mix)

theorem blend {n : ℕ} (hn : 0 < n) (X Y : Fin n → Law) (u : Fin n → ℝ)
    (h : ∀ i, Mesh.Edge (X i) (Y i) (u i)) :
    Mesh.Edge (mix hn X) (mix hn Y) (avg u) := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simpa [mix,avg] using h 0
    | succ n =>
      rw [mix,mix,Weave.average_step (Nat.succ_pos n)]
      exact Mesh.Edge.mix _ (ih _ _ _ _ (fun i => h i.succ)) (h 0)

theorem triangle {n : ℕ} (u : Fin n → ℝ) : |avg u| ≤ avg (fun i => |u i|) := by
  rw [avg,avg,abs_div,abs_of_nonneg (show (0:ℝ) ≤ n by positivity)]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg n)

variable (S : Batch μ)

theorem sum (ha : 0 ≤ a) (hb : b ≤ 1) :
    Subpath.score (⇑S.speed) a b =
      avg (fun i => Subpath.score (⇑(S.trial i).speed) a b) := by
  have he : ⇑S.speed =ᵐ[volume.restrict (Ioc a b)] S.mean :=
    ae_mono (Measure.restrict_mono (Ioc_subset_Ioc ha hb) le_rfl) S.speed_ae
  have hi i : Integrable (⇑(S.trial i).speed) (volume.restrict (Ioc a b)) :=
    ((Lp.memLp _).integrable one_le_two).mono_measure
      (Measure.restrict_mono (Ioc_subset_Ioc ha hb) le_rfl)
  simp only [Subpath.score,integral_congr_ae he,Pulse.Batch.mean,avg,integral_div,
    integral_finsetSum _ (fun i _ => hi i),← Finset.sum_div]
  exact div_right_comm _ _ _

theorem population (h : S.Standard) :
    Subpath.Curve (Weave.population S) (⇑S.speed) := by
  refine ⟨(Lp.memLp _).integrable one_le_two,fun _ => Weave.population_moment h,?_⟩
  intro x y hx hxy hy
  rw [sum S hx hy]
  exact (blend S.nonempty _ _ _ (fun i => branch (S.trial i) hx hxy hy)).decrease
    ⟨abs_nonneg _,triangle _⟩

end RegularCapacity.Leaf
end
