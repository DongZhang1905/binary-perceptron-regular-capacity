import RegularCapacity.Leaf.Density

/-!
# A fresh normal coordinate and its covariance with the next state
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
variable (B : IsFilteredPreBrownian W F μ) (g : Space μ F 1)

def step (W : NNReal → Ω → ℝ) (s t : NNReal) (ω : Ω) : ℝ :=
  (W t ω-W s ω)/√((t:ℝ)-s)

include B

omit [IsProbabilityMeasure μ] in
theorem step_meas (s t : NNReal) : Measurable (step W s t) :=
  ((B.measurable_eval t).sub (B.measurable_eval s)).div_const _

omit [IsProbabilityMeasure μ] in
theorem gaussian (hs : s < t) : MeasurePreserving (step W s t) μ normal := by
  let r := √((t:ℝ)-s)
  have hp : 0 < (t:ℝ)-s := sub_pos.mpr hs
  have hr : 0 < r := Real.sqrt_pos.mpr hp
  have hi : μ.map (W t - W s) = Smoothing.noise s t :=
    (Measure.map_congr ((Brownian.obs_eq B.toIsPreBrownianReal t).sub
      (Brownian.obs_eq B.toIsPreBrownianReal s))).trans
        (Smoothing.increment_law B.toIsPreBrownianReal hs.le)
  have he : r ^ 2 = ((t - s:NNReal):ℝ) := by rw [NNReal.coe_sub hs.le,Real.sq_sqrt hp.le]
  have hu := Smoothing.scale he
  have hm : Measurable (fun x : ℝ => x/r) := measurable_id.div_const _
  refine ⟨step_meas B s t,?_⟩
  change μ.map ((fun x : ℝ => x/r) ∘ (W t-W s)) = _
  rw [← Measure.map_map hm ((B.measurable_eval t).sub (B.measurable_eval s)),hi,
    Smoothing.noise,← hu.map_eq,Measure.map_map hm hu.measurable]
  have hh : ((fun x : ℝ => x/r) ∘ (fun x : ℝ => r*x)) = id := by
    ext x;exact mul_div_cancel_left₀ _ hr.ne'
  rw [hh,Measure.map_id]

theorem joint (h : Sign B g) (hs : s < t) :
    Connector.Joint μ (state B g s) (step W s t) (state B g t)
      (law B g h s) (law B g h t) := by
  have hi : IndepFun (state B g s) (W t-W s) μ :=
    indep_of_indep_of_le_left (B.indep s t hs.le).symm (known B g s).comap_le
  have hj : IndepFun (state B g s) (step W s t) μ :=
    hi.comp measurable_id (measurable_id.div_const _)
  refine ⟨⟨(measurable B g s).prodMk (step_meas B _ _),?_⟩,
    preserves B g h _,condition B g hs.le⟩
  unfold Connector.pair
  rw [hj.map_prod_eq_prod_map_map (measurable B g s).aemeasurable
    (step_meas B _ _).aemeasurable,(preserves B g h s).map_eq,(gaussian B hs).map_eq]
  rfl

theorem pairing (hs : s ≤ t) (ht : t ≤ 1) :
    (∫ ω, (W t ω - W s ω)*state B g t ω ∂μ) = ∫ x in Ioc (s:ℝ) t, mean g x := by
  have he : ⇑(J B (block μ hs ht MeasurableSet.univ)) =ᵐ[μ] W t-W s := by
    have hv := Innovation.step B hs ht MeasurableSet.univ
    rw [indicator_univ] at hv
    exact hv
  have hm : StronglyMeasurable[F t] (W t-W s) :=
    (B.stronglyAdapted t).sub ((B.stronglyAdapted s).mono (F.mono hs))
  have hi := (Lp.memLp (J B (block μ hs ht MeasurableSet.univ))).ae_eq he
  have hg := Lp.memLp (J B g)
  have hx : (∫ ω, (W t ω-W s ω)*state B g t ω ∂μ) = ⟪J B (block μ hs ht MeasurableSet.univ),J B g⟫_ℝ := by
    rw [Response.pairing he .rfl]
    have hc := condExp_mul_of_stronglyMeasurable_left hm (hi.integrable_mul hg)
      (hg.integrable one_le_two)
    exact (integral_congr_ae hc.symm).trans (integral_condExp (F.le t))
  rw [hx,Innovation.scalar,real_inner_comm,block_inner,linear g hs ht]

theorem cov (hs : s ≤ t) (ht : t ≤ 1) :
    Connector.Cov μ (step W s t) (state B g t) = Subpath.score (mean g) s t := by
  simp only [Connector.Cov,step,div_mul_eq_mul_div,integral_div,pairing B g hs ht,Subpath.score]

end RegularCapacity.Leaf
end

/-!
# Taking the absolute score by reflection and mixing the conditional laws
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
variable (B : IsFilteredPreBrownian W F μ) (g : Space μ F 1)

omit [IsProbabilityMeasure μ] in
theorem reflect {X G Y : Ω → ℝ} {M N : Law} (h : Connector.Joint μ X G Y M N) :
    Connector.Joint μ X (fun ω => (-1:ℝ)*G ω) Y M N := by
  have he : MeasurePreserving (fun x : ℝ => (-1:ℝ)*x) normal normal :=
    Smoothing.scale (r := 1) (by norm_num)
  exact ⟨((MeasurePreserving.id M.μ).prod he).comp h.input,h.output,h.condition⟩

theorem absolute {X G Y : Ω → ℝ} {M N : Law} (h : Connector.Joint μ X G Y M N) :
    Mesh.Edge M N |Connector.Cov μ G Y| := by
  refine ⟨abs_nonneg _,?_⟩
  rcases le_total 0 (Connector.Cov μ G Y) with hn|hn
  · exact Sampling.prescribe h ⟨abs_nonneg _,(abs_of_nonneg hn).le⟩
  refine Sampling.prescribe (reflect h) ⟨abs_nonneg _,?_⟩
  rw [abs_of_nonpos hn]
  simp only [Connector.Cov,neg_mul,one_mul,integral_neg]
  exact le_rfl

theorem edge (h : Sign B g) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    Mesh.Edge (law B g h a) (law B g h b) |Subpath.score (mean g) a b| := by
  let u : NNReal := ⟨a,ha⟩
  let v : NNReal := ⟨b,ha.trans hab.le⟩
  have hs : u < v := hab
  have ht : v ≤ 1 := hb
  have hp := absolute (joint B g h hs)
  rw [cov B g hs.le ht] at hp
  exact hp

theorem unit (h : Sign B g) (hr : ∀ᵐ t ∂timeMeasure, rate g t = 1)
    (ha : a ∈ Icc (0:ℝ) 1) :
    (law B g h a).moment = a := by
  have he := moment B g h (s := ⟨a,ha.1⟩) (show (⟨a,ha.1⟩:NNReal) ≤ 1 from ha.2)
  refine he.trans ?_
  have hi := ae_mono (Measure.restrict_mono (Ioc_subset_Ioc le_rfl ha.2) le_rfl) hr
  change (∫ r in Ioc 0 a, rate g r) = a
  rw [integral_congr_ae hi,setIntegral_const,smul_eq_mul,mul_one,Real.volume_real_Ioc,
    sub_zero,max_eq_left ha.1]

theorem curve (h : Sign B g) (hr : ∀ᵐ t ∂timeMeasure, rate g t = 1) :
    Subpath.Curve (law B g h) (mean g) :=
  ⟨mean_int g,fun _ => unit B g h hr,fun _ _ => edge B g h⟩

/-- The weak forward equation and the affinity inequality follow from the
one-step Gaussian transitions, even with extra adapted information. -/
theorem realize (h : Sign B g) (hr : ∀ᵐ t ∂timeMeasure, rate g t = 1) :
    ∃ P : Path, Full P ∧ (∀ t ∈ Icc (0:ℝ) 1, P.state t = law B g h t) ∧
      ∀ᵐ t ∂timeMeasure, mean g t ^ 2 ≤ P.h t ^ 2 :=
  (curve B g h hr).realize

end RegularCapacity.Leaf
end
