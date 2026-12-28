import RegularCapacity.Physical.Isometry

/-!
# Time slices and the pairing with the actual volatility change
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Physical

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
open Noise (head)
variable {V : NNReal → Ω → ℝ} {H : IsPreBrownianReal V μ} {B : IsFilteredPreBrownian W F μ}
  {C : Warp.Clock} {D : Lp ℝ 2 μ} {x y : ℝ} {u v : NNReal}
open Stochastic (Integrand ito)
open RegularCapacity.Positive (natural)
open scoped Classical
open Projection (Information)
open ScalarClock (q velocity Schedule forecast)
variable {g : Space μ F 1} {k : Integrand H} {p : ℝ → ℝ}

def sliceAt (f : Space μ F 1) (t : ℝ) : Lp ℝ 2 μ :=
  if h : MemLp (fun ω => f (t.toNNReal,ω)) 2 μ then h.toLp _ else 0

theorem sliceAt_ae (f : Space μ F 1) :
    ∀ᵐ r ∂timeMeasure, ⇑(sliceAt f r) =ᵐ[μ] fun ω => f (r.toNNReal,ω) := by
  rw [ScalarClock.timeMeasure,← Carry.time_law,measurableEmbedding_nnrealCoe.ae_map_iff]
  have hi := memLp_prod_of_lp 1 F f
  filter_upwards [hi.integrable_sq.prod_right_ae,hi.aestronglyMeasurable.prodMk_left]
    with t ht hm
  have hu := (memLp_two_iff_integrable_sq hm).mpr ht
  rw [sliceAt,Real.toNNReal_coe,dite_eq_left hu]
  exact hu.coeFn_toLp

theorem energy (f : Space μ F 1) :
    (fun t => ‖sliceAt f t‖^2) =ᵐ[timeMeasure] Leaf.rate f := by
  filter_upwards [sliceAt_ae f] with t ht
  rw [Projection.norm_sq]
  exact integral_congr_ae (ht.fun_comp (· ^ 2))

theorem bracket (f g : Space μ F 1) :
    Integrable (fun t => ⟪sliceAt f t,sliceAt g t⟫_ℝ) timeMeasure ∧
    (∫ t, ⟪sliceAt f t,sliceAt g t⟫_ℝ ∂timeMeasure) = ⟪f,g⟫_ℝ := by
  let M (z : NNReal × Ω) := f z * g z
  have hm : Measurable[F.predictable] M :=
    (Lp.stronglyMeasurable f).measurable.mul (Lp.stronglyMeasurable g).measurable
  have hi : Integrable M ((timeMeasureT 1).prod μ) :=
    (memLp_prod_of_lp 1 F f).integrable_mul (memLp_prod_of_lp 1 F g)
  have he : (fun t => ⟪sliceAt f t,sliceAt g t⟫_ℝ) =ᵐ[timeMeasure]
      fun t => ∫ ω, M (t.toNNReal,ω) ∂μ := by
    filter_upwards [sliceAt_ae f,sliceAt_ae g] with t ht hu
    exact Response.pairing ht hu
  constructor
  · apply Integrable.congr _ he.symm
    rw [ScalarClock.timeMeasure,← Carry.time_law,measurableEmbedding_nnrealCoe.integrable_map_iff]
    simpa only [Function.comp_def,Real.toNNReal_coe] using hi.integral_prod_left
  let : MeasurableSpace (NNReal × Ω) := F.predictable
  rw [integral_congr_ae he,Response.pairing .rfl .rfl]
  have hv := Leaf.band hm hi (show (0:NNReal) ≤ 1 by norm_num) le_rfl
  have hc : (Ioc (0:NNReal) 1 ×ˢ (univ : Set Ω)) =ᵐ[domain μ F 1] univ := by
    filter_upwards [ae_fst_mem_Ioc_trimMeasureT (μ := μ) 1 F] with z hz
    exact ⟨fun _ => mem_univ _,fun _ => ⟨hz,mem_univ _⟩⟩
  rw [setIntegral_congr_set hc,setIntegral_univ,NNReal.coe_zero,NNReal.coe_one] at hv
  exact hv.symm

theorem Aligned.sliceAt_eq (h : Aligned B H C) (k : Integrand H) :
    ∀ᵐ t ∂timeMeasure, sliceAt (transport B H k) t =
      √(C.d t) • ScalarTest.fiber H k (C.time t) := by
  filter_upwards [h.formula k,sliceAt_ae (transport B H k),
    C.pull (ScalarTest.fiber_ae H k)] with t ht hg hu
  apply Lp.ext
  rcases (C.nonneg t).eq_or_lt with hd|hd
  · rw [← hd,Real.sqrt_zero,zero_smul]
    filter_upwards [ht,hg] with ω hw hx
    simp [hx,hw,← hd]
  filter_upwards [ht,hg,hu hd,Lp.coeFn_smul (√(C.d t)) (ScalarTest.fiber H k (C.time t))]
    with ω hw hx hy hs
  rw [hx,hw,hs,Pi.smul_apply,smul_eq_mul,hy]

end RegularCapacity.Physical
end

/-!
# Predicting a variance-time test with all information in physical time
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Physical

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
open Noise (head)
variable {V : NNReal → Ω → ℝ} {H : IsPreBrownianReal V μ} {B : IsFilteredPreBrownian W F μ}
  {C : Warp.Clock} {D : Lp ℝ 2 μ} {x y : ℝ} {u v : NNReal}
open Stochastic (Integrand ito)
open RegularCapacity.Positive (natural)
open scoped Classical
open Projection (Information)
open ScalarClock (q velocity Schedule forecast)
variable {g : Space μ F 1} {k : Integrand H} {p : ℝ → ℝ}

def info (F : Filtration NNReal mΩ) : Information Ω where
  sigma t := F t.toNNReal
  mono := fun _ _ h => F.mono (Real.toNNReal_mono h)
  le _ := F.le _

theorem orthogonal (B : IsFilteredPreBrownian W F μ) (g : Space μ F 1)
    (ht : t ≤ 1) (hz : ∀ᵐ r ∂timeMeasure, r ≤ (t:ℝ) → Leaf.rate g r = 0)
    {Y : Lp ℝ 2 μ} (hy : AEStronglyMeasurable[F t] (⇑Y) μ) :
    ⟪J B g,Y⟫_ℝ = 0 := by
  have hh := itoProcessCLM_norm_sq B ht B.measurable_eval g
  rw [Leaf.quadratic g (show 0 ≤ t by positivity) ht,NNReal.coe_zero] at hh
  have he : (∫ r in Ioc (0:ℝ) t, Leaf.rate g r) = 0 := by
    apply integral_eq_zero_of_ae
    have hl : volume.restrict (Ioc (0:ℝ) t) ≤ timeMeasure :=
      Measure.restrict_mono (Ioc_subset_Ioc le_rfl (show (t:ℝ) ≤ 1 from ht)) le_rfl
    filter_upwards [ae_mono hl hz,ae_restrict_mem measurableSet_Ioc] with r hr hm
    exact hr hm.2
  rw [he,sq_eq_zero_iff,norm_eq_zero] at hh
  have hc := itoIntegralProcessGen_isMartingale B 1 B.measurable_eval g ht
  rw [itoProcessCLM_terminal_eq,hh] at hc
  have hs : (info F).sigma t = F t := by simp [info]
  have hp : ((info F).past μ).predict t (J B g) = 0 := by
    apply Lp.ext
    have hu := (info F).prediction t (J B g)
    rw [hs] at hu
    exact hu.trans hc
  have hy' : Y ∈ ((info F).past μ).space t :=
    mem_lpMeas_iff_aestronglyMeasurable.mpr (by rw [hs]; exact hy)
  have h := (Submodule.mem_orthogonal' _ _).mp (((info F).past μ).orthogonal t (J B g)) Y hy'
  rwa [Projection.Past.residual,hp,sub_zero] at h

theorem Aligned.later (h : Aligned B H C) (k : Integrand H) (t : ℝ) :
    ∀ᵐ r ∂timeMeasure, r ≤ t →
      Leaf.rate (transport B H (k-ScalarRow.multiply H (ScalarRow.through (C.time t)) k)) r = 0 := by
  let d := ScalarRow.multiply H (ScalarRow.through (C.time t)) k
  have hh : ∀ᵐ u ∂timeMeasure, u ≤ C.time t → Carry.density H (k-d) u = 0 := by
    filter_upwards [ScalarClock.domain,ScalarRow.slice H (Lp.coeFn_sub k d),
      ScalarRow.slice H (ScalarRow.multiply_ae H (ScalarRow.through (C.time t)) k)]
      with u hu hv he
    intro ht
    apply integral_eq_zero_of_ae
    filter_upwards [hv,he] with ω hx hy
    rw [hx,Pi.sub_apply]
    unfold d
    rw [hy]
    simp [ScalarRow.through,Real.coe_toNNReal _ hu.1,ht]
  filter_upwards [h.rate (k-d),C.pull hh] with r hr hx
  intro ht
  change Leaf.rate (transport B H (k-d)) r = _
  rw [hr]
  rcases (C.nonneg r).eq_or_lt with hz|hz
  · rw [← hz,zero_mul]
  rw [hx hz (C.monotone ht),mul_zero]

theorem Aligned.history_pair (h : Aligned B H C) (k : Integrand H) (x : ℝ)
    (ha : a ∈ Icc (0:ℝ) 1) {Y : Lp ℝ 2 μ}
    (hy : AEStronglyMeasurable[F a.toNNReal] (⇑Y) μ) :
    ⟪forecast H x k (C.time a),Y⟫_ℝ = ⟪Carry.correction H x k,Y⟫_ℝ := by
  let d := ScalarRow.multiply H (ScalarRow.through (C.time a)) k
  have ht : a.toNNReal ≤ 1 := by simpa using Real.toNNReal_le_toNNReal ha.2
  have hv := orthogonal B (transport B H (k-d)) ht
    (by rw [Real.coe_toNNReal _ ha.1];exact h.later k a) hy
  rw [h.integral,map_sub,inner_sub_left] at hv
  rw [ScalarRow.forecast_eq H (C.range a),Carry.correction,Carry.correction,inner_add_left,
    inner_add_left,sub_eq_zero.mp hv]

end RegularCapacity.Physical
end
