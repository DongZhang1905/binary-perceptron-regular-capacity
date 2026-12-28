import RegularCapacity.Noise.Normal

/-!
# Leaving the Brownian increments beyond time one unchanged
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Noise

open MeasureTheory Filter Topology Set
open ProbabilityTheory Projection ScalarClock
open Stochastic (Integrand ito)
open scoped InnerProductSpace
open MathFin.FilteredIto.CommonPredictable
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : NNReal → Ω → ℝ} (H : IsPreBrownianReal W μ) {s t : ℝ}
variable {X : Lp ℝ 2 μ}

theorem coord_inner (a b : NNReal) :
    ⟪coord H a,coord H b⟫_ℝ = min (a:ℝ) b := by
  have hc := H.congr (C := fun t ω => coord H t ω) (fun t => (coord_ae H t).symm)
  rw [← cov H (coord_mem H _) (coord_mem H _),hc.covariance_eval,NNReal.coe_min]

theorem head_cov (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    ⟪head s,head t⟫_ℝ = min s t := by
  have h := isPreBrownianReal_preBrownian
  rw [← (integrate h).inner_map_map,initial h hs,initial h ht,coord_inner,
    Real.coe_toNNReal _ hs.1,Real.coe_toNNReal _ ht.1]

def extra (t : NNReal) := coord H t - coord H (min t 1)

theorem extra_inner (t : NNReal) (u : Space) :
    ⟪extra H t,integrate H u⟫_ℝ = 0 := by
  let L := (integrate H).toContinuousLinearMap
  have he : ContinuousLinearMap.adjoint L (extra H t) = 0 := by
    apply zero
    intro r hr
    rw [ContinuousLinearMap.adjoint_inner_left]
    change ⟪extra H t,integrate H (head r)⟫_ℝ = 0
    rw [initial H hr,extra,inner_sub_left,coord_inner,coord_inner,NNReal.coe_min,NNReal.coe_one,
      Real.coe_toNNReal _ hr.1,min_assoc,min_eq_right hr.2,sub_self]
  change ⟪extra H t,L u⟫_ℝ = 0
  rw [← ContinuousLinearMap.adjoint_inner_left,he,inner_zero_left]

theorem extra_cov (a b : NNReal) (hab : a ≤ b) :
    ⟪extra H a,extra H b⟫_ℝ = (a:ℝ) - min (a:ℝ) 1 := by
  simp only [extra,inner_sub_left,inner_sub_right,coord_inner,NNReal.coe_min,NNReal.coe_one]
  have hh : (a:ℝ) ≤ b := NNReal.coe_le_coe.mpr hab
  rw [min_eq_left hh,← min_assoc,min_eq_left hh,min_eq_left ((min_le_left _ _).trans hh),
    min_eq_left (min_le_min hh le_rfl),sub_self,sub_zero]

end RegularCapacity.Noise
end

/-!
# An arbitrary deterministic isometry produces a new Brownian driver
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Noise

open MeasureTheory Filter Topology Set
open ProbabilityTheory Projection ScalarClock
open Stochastic (Integrand ito)
open scoped InnerProductSpace
open MathFin.FilteredIto.CommonPredictable
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : NNReal → Ω → ℝ} (H : IsPreBrownianReal W μ) {s t : ℝ}
variable {X : Lp ℝ 2 μ}
variable (J : Space →ₗᵢ[ℝ] Space)

def entry (t : NNReal) := integrate H (J (head (min (t:ℝ) 1))) + extra H t

def driver (t : NNReal) (ω : Ω) := entry H J t ω

theorem entry_known (t : NNReal) : entry H J t ∈ first H :=
  Submodule.add_mem _ (integrate_mem H _) (Submodule.sub_mem _ (coord_mem H _) (coord_mem H _))

theorem entry_cov (s t : NNReal) (hst : s ≤ t) :
    ⟪entry H J s,entry H J t⟫_ℝ = (s:ℝ) := by
  have h (r : NNReal) : min (r:ℝ) 1 ∈ Icc (0:ℝ) 1 :=
    ⟨le_min r.coe_nonneg zero_le_one,min_le_right _ _⟩
  rw [entry,entry,inner_add_left,inner_add_right,inner_add_right,extra_inner,
    real_inner_comm (extra H t) _,extra_inner,extra_cov H s t hst,(integrate H).inner_map_map,
    J.inner_map_map,head_cov (h s) (h t),min_eq_left
      (min_le_min (NNReal.coe_le_coe.mpr hst) le_rfl)]
  ring

theorem valid : IsPreBrownianReal (driver H J) μ :=
  brownian H (entry H J) (entry_known H J) (entry_cov H J)

theorem driver_meas (t : NNReal) : Measurable (driver H J t) :=
  (Lp.stronglyMeasurable _).measurable

theorem transform (u : Space) : integrate (valid H J) u = integrate H (J u) := by
  let L := (integrate (valid H J)).toContinuousLinearMap -
    (integrate H).toContinuousLinearMap.comp J.toContinuousLinearMap
  have hz : L.ker = ⊤ := by
    refine dense _ L.isClosed_ker ?_
    intro t ht
    change integrate (valid H J) (head t) - integrate H (J (head t)) = 0
    rw [sub_eq_zero,initial _ ht]
    have he : coord (valid H J) t.toNNReal = entry H J t.toNNReal :=
      Lp.ext (coord_ae (valid H J) _)
    have hu : t.toNNReal ≤ 1 := by simpa using Real.toNNReal_le_toNNReal ht.2
    rw [he,entry,extra,min_eq_left hu,sub_self,add_zero,Real.coe_toNNReal _ ht.1,
      min_eq_left ht.2]
  exact sub_eq_zero.mp (show u ∈ L.ker by rw [hz]; exact Submodule.mem_top)

end RegularCapacity.Noise
end

/-!
# Which deterministic integrals are already known by a given time?
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Noise

open MeasureTheory Filter Topology Set
open ProbabilityTheory Projection ScalarClock
open Stochastic (Integrand ito)
open scoped InnerProductSpace
open MathFin.FilteredIto.CommonPredictable
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : NNReal → Ω → ℝ} (H : IsPreBrownianReal W μ) {s t : ℝ}
variable {X : Lp ℝ 2 μ}

def Early (t : ℝ) (u : Space) := ∀ᵐ r ∂timeMeasure, t < r → u r = 0

theorem head_early (t : ℝ) : Early t (head t) := by
  filter_upwards [head_ae t] with r hr
  intro ht
  simp [hr,not_le.mpr ht]

theorem known (ht : t ∈ Icc (0:ℝ) 1) {u : Space} (hu : Early t u) :
    integrate H u ∈ (Bridge.filtration H).space t := by
  have he : ScalarRow.multiply H (ScalarRow.through t) (deterministic H u) =
      deterministic H u := by
    let : MeasurableSpace (NNReal × Ω) := (Stochastic.past H).predictable
    apply Lp.ext
    filter_upwards [ScalarRow.multiply_ae H (ScalarRow.through t) (deterministic H u),
      deterministic_ae H u,(axis H).quasiMeasurePreserving.ae hu] with z hz hv hh
    rw [hz,hv]
    by_cases h : (z.1:ℝ) ≤ t
    · simp [ScalarRow.through,h]
    rw [hh (lt_of_not_ge h),mul_zero]
  have hr : t.toNNReal ≤ 1 := by simpa using Real.toNNReal_le_toNNReal ht.2
  have hy := (Stochastic.predict_eq H t.toNNReal (ito H (deterministic H u))).trans
    (Stochastic.process H hr _)
  rw [Real.coe_toNNReal _ ht.1,ScalarRow.stop H ht,he] at hy
  exact Submodule.starProjection_eq_self_iff.mp (Lp.ext hy)

variable {V : NNReal → Ω → ℝ} (K : IsPreBrownianReal V μ)
open RegularCapacity.Positive

omit [IsProbabilityMeasure μ] in
theorem history_le
    (he : ∀ r : NNReal, (r:ℝ) ≤ s → coord H r ∈ (Bridge.filtration K).space t) :
    (natural H).sigma s ≤ eventuallyMeasurableSpace ((natural K).sigma t) (ae μ) := by
  apply iSup_le
  intro r
  apply iSup_le
  intro hr
  have hv : AEStronglyMeasurable[(natural K).sigma t] (Brownian.obs H r) μ :=
    (mem_lpMeas_iff_aestronglyMeasurable.mp (he r hr)).congr
      ((coord_ae H r).trans (Brownian.obs_eq H r))
  obtain ⟨b,hb,ha⟩ := hv
  exact (show Measurable[eventuallyMeasurableSpace ((natural K).sigma t) (ae μ)]
      (Brownian.obs H r) from hb.measurable.eventuallyMeasurable_of_eventuallyEq ha).comap_le

end RegularCapacity.Noise
end

/-!
# History inclusion and equality through a deterministic isometry
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Noise

open MeasureTheory Filter Topology Set
open ProbabilityTheory Projection ScalarClock
open Stochastic (Integrand ito)
open scoped InnerProductSpace
open MathFin.FilteredIto.CommonPredictable
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : NNReal → Ω → ℝ} (H : IsPreBrownianReal W μ) {s t : ℝ}
variable {X : Lp ℝ 2 μ}
variable (J : Space →ₗᵢ[ℝ] Space)

variable {V : NNReal → Ω → ℝ} (K : IsPreBrownianReal V μ)
open RegularCapacity.Positive

theorem space_le
    (he : ∀ r : NNReal, (r:ℝ) ≤ s → coord H r ∈ (Bridge.filtration K).space t) :
    (Bridge.filtration H).space s ≤ (Bridge.filtration K).space t := by
  intro X hX
  have hi := (Lp.memLp X).integrable (by norm_num : (1:ENNReal) ≤ 2)
  have hm : AEStronglyMeasurable[(natural H).sigma s] (⇑X) μ :=
    mem_lpMeas_iff_aestronglyMeasurable.mp hX
  have hj := Stochastic.joined ((natural K).le t) ((natural H).le s) (history_le H K he) hi
  have hx := condExp_of_aestronglyMeasurable'
    (sup_le ((natural K).le t) ((natural H).le s)) (hm.mono le_sup_right) hi
  exact Submodule.starProjection_eq_self_iff.mp
    (Lp.ext (((natural K).prediction t X).trans (hj.trans hx)))

theorem past_le (hs : s ≤ 1) (ht : t ∈ Icc (0:ℝ) 1)
    (he : ∀ r ∈ Icc (0:ℝ) s, Early t (J (head r))) :
    (Bridge.filtration (valid H J)).space s ≤ (Bridge.filtration H).space t := by
  apply space_le
  intro r hr
  have h1 : (r:ℝ) ∈ Icc (0:ℝ) 1 := ⟨r.coe_nonneg,hr.trans hs⟩
  rw [← (show (r:ℝ).toNNReal = r from Real.toNNReal_coe),← initial (valid H J) h1,transform]
  exact known H ht (he r ⟨r.coe_nonneg,hr⟩)

theorem past_ge (hs : s ≤ 1) (ht : t ∈ Icc (0:ℝ) 1)
    (he : ∀ r ∈ Icc (0:ℝ) s, ∃ u : Space, Early t u ∧ J u = head r) :
    (Bridge.filtration H).space s ≤ (Bridge.filtration (valid H J)).space t := by
  apply space_le
  intro r hr
  obtain ⟨u,hu,heq⟩ := he r ⟨r.coe_nonneg,hr⟩
  have h1 : (r:ℝ) ∈ Icc (0:ℝ) 1 := ⟨r.coe_nonneg,hr.trans hs⟩
  rw [← (show (r:ℝ).toNNReal = r from Real.toNNReal_coe),← initial H h1,← heq,← transform]
  exact known _ ht hu

end RegularCapacity.Noise
end
