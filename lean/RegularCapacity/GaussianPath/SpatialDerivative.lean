import RegularCapacity.GaussianPath.FlowControl

/-!
# Differentiation at a common set of times for all compactly supported tests
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open Obstruction LimitClock
universe u
variable {a : ℝ} {E : ℕ → Experiment.{u}}
variable {ω : ∀ i, Sample (E i)} {K : ℝ} {q : ℕ → Probe}
variable {p t : ℝ → ℝ}
open Spectral Endpoint
variable {v : ℕ → ℕ} {x : ℝ}
open Columns
variable {A : ℕ → ℕ → Law}
variable {P : Path}
variable {ν : ℝ → ProbabilityMeasure ℝ}
variable {y B C : ℝ} {b : Channel} {f g : Trial}

theorem filter_approx {α : Type*} {l : Filter α} [l.NeBot] {f : α → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ (g : α → ℝ) (z : ℝ), Tendsto g l (𝓝 z) ∧
      ∀ y, |f y-g y| ≤ ε) : ∃ z, Tendsto f l (𝓝 z) := by
  apply cauchy_map_iff_exists_tendsto.1
  refine Metric.cauchy_iff.2 ⟨inferInstance,fun ε hε => ?_⟩
  obtain ⟨g,z,hg,he⟩ := h (ε/5) (by positivity)
  refine ⟨Metric.ball z (2*(ε/5)),mem_map'.2 ?_,?_⟩
  · filter_upwards [Metric.tendsto_nhds.mp hg (ε/5) (by positivity)] with y hy
    have hh := he y
    rw [← Real.dist_eq] at hh
    exact Metric.mem_ball.mpr (by linarith only [dist_triangle (f y) (g y) z,hh,hy])
  · intro x hx y hy
    have hs := Metric.mem_ball.1 hx
    have ht := Metric.mem_ball.1 hy
    linarith only [dist_triangle x z y,dist_comm y z,hs,ht,hε]

def Common (U : Primitive) (x : ℝ) : Prop :=
  ∀ b f, DifferentiableAt ℝ (U b f) x

variable {U : Primitive}

namespace Observed
variable (h : Observed a E ω K q p t P ν U)
include h

theorem slope_gap (b : Channel) (hf : ∀ z, |f z-g z| ≤ C) (x y : ℝ) :
    |slope (U b f) x y - slope (U b g) x y| ≤ C * maxRate a K := by
  have ht := (h.lipschitz b (f := f-g) hf).norm_sub_le y x
  have he : |U b (f-g) y-U b (f-g) x| ≤ C*maxRate a K*|y-x| := by
    simpa only [Real.norm_eq_abs] using! ht
  rw [slope_def_field,slope_def_field,← sub_div,abs_div]
  by_cases hy : y = x
  · simp only [hy,sub_self,abs_zero,div_zero]
    exact mul_nonneg ((abs_nonneg _).trans (hf 0)) h.maxRate_pos.le
  rw [h.sub,h.sub,sub_sub_sub_comm] at he
  exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.2 hy))).mpr he

theorem common : ∀ᵐ x ∂window, Common U x := by
  obtain ⟨F,hF⟩ := dense_single
  have hl (b : Channel) (j : ℕ) : ∀ᵐ x ∂window, DifferentiableAt ℝ (U b (F j)) x := by
    obtain ⟨_,hh⟩ := h.lip b (F j)
    exact ae_restrict_of_ae hh.ae_differentiableAt_real
  filter_upwards [ae_all_iff.mpr (fun b => ae_all_iff.mpr (hl b))] with x hx
  intro b f
  have hs (ε : ℝ) (hε : 0 < ε) : ∃ g : ℝ → ℝ, ∃ z, Tendsto g (𝓝[≠] x) (𝓝 z) ∧
      ∀ y, |slope (U b f) x y-g y| ≤ ε := by
    obtain ⟨j,hj⟩ := hF f _ (div_pos hε h.maxRate_pos)
    refine ⟨_,_,hasDerivAt_iff_tendsto_slope.1 (hx b j).hasDerivAt,fun y => ?_⟩
    exact (h.slope_gap b (f := f) (g := F j) hj x y).trans
      (div_mul_cancel₀ _ h.maxRate_pos.ne').le
  obtain ⟨z,hz⟩ := filter_approx hs
  exact (hasDerivAt_iff_tendsto_slope.2 hz).differentiableAt

end Observed

end RegularCapacity.GaussianPath
end

/-!
# Positive and signed linear functionals at a time of common differentiability
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open Obstruction LimitClock
universe u
variable {a : ℝ} {E : ℕ → Experiment.{u}}
variable {ω : ∀ i, Sample (E i)} {K : ℝ} {q : ℕ → Probe}
variable {p t : ℝ → ℝ}
open Spectral Endpoint
variable {v : ℕ → ℕ} {x : ℝ}
open Columns
variable {A : ℕ → ℕ → Law}
variable {P : Path}
variable {ν : ℝ → ProbabilityMeasure ℝ}
variable {y B C : ℝ} {b : Channel} {f g : Trial}
variable {U : Primitive}
namespace Observed
variable (h : Observed a E ω K q p t P ν U)
include h

theorem rate_bound (b : Channel) (x : ℝ) (hf : ∀ y, |f y| ≤ C) :
    |deriv (U b f) x| ≤ C * maxRate a K := by
  simpa only [Real.norm_eq_abs] using! norm_deriv_le_of_lipschitz (x₀ := x)
    (h.lipschitz b hf)

theorem sub_deriv (hx : Common U x) (b : Channel) (f g : Trial) :
    deriv (U b (f-g)) x = deriv (U b f) x - deriv (U b g) x := by
  have he : U b (f-g) = U b f - U b g := funext (h.sub b f g)
  rw [he,deriv_sub (hx b f) (hx b g)]

theorem add_deriv (hx : Common U x) (b : Channel) (f g : Trial) :
    deriv (U b (f+g)) x = deriv (U b f) x + deriv (U b g) x := by
  have he := h.sub_deriv hx b (f+g) g
  rw [add_sub_cancel_right] at he
  exact (eq_sub_iff_add_eq.mp he).symm

theorem scale_deriv (x : ℝ) (b : Channel) (c : ℝ) (f : Trial) :
    deriv (U b (c • f)) x = c * deriv (U b f) x := by
  have he : U b (c • f) = fun y => c * U b f y := funext (h.smul b c f)
  rw [he,deriv_const_mul_field]

def instant (h : Observed a E ω K q p t P ν U) (hx : Common U x) (b : Channel) :
    Trial →ₗ[ℝ] ℝ where
  toFun f := deriv (U b f) x / a
  map_add' f g := by rw [h.add_deriv hx,add_div]
  map_smul' r f := by rw [h.scale_deriv, mul_div_assoc]; rfl

def varTest (h : Observed a E ω K q p t P ν U) (hx : Common U x) : Trial →ₚ[ℝ] ℝ where
  toLinearMap := h.instant hx .variance
  monotone' := by
    intro f g hfg
    have hg : 0 ≤ g-f := sub_nonneg.mpr hfg
    have he : 0 ≤ h.instant hx .variance (g-f) :=
      div_nonneg (h.variance_mono hg).deriv_nonneg h.positive.le
    rw [map_sub] at he
    exact sub_nonneg.mp he

end Observed

end RegularCapacity.GaussianPath
end

/-!
# A finite measure on the line for the tested row variance
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open Obstruction LimitClock
universe u
variable {a : ℝ} {E : ℕ → Experiment.{u}}
variable {ω : ∀ i, Sample (E i)} {K : ℝ} {q : ℕ → Probe}
variable {p t : ℝ → ℝ}
open Spectral Endpoint
variable {v : ℕ → ℕ} {x : ℝ}
open Columns
variable {A : ℕ → ℕ → Law}
variable {P : Path}
variable {ν : ℝ → ProbabilityMeasure ℝ}
variable {y B C : ℝ} {b : Channel} {f g : Trial}

theorem rmk_finite_bound (L : Trial →ₚ[ℝ] ℝ) (h : ∀ f : Trial, (∀ x, |f x| ≤ 1) → L f ≤ B) :
    RealRMK.rieszMeasure L univ ≤ ENNReal.ofReal B := by
  let K (n : ℕ) := Icc (-(n:ℝ)) n
  have hm : Monotone K := fun i j h' => Icc_subset_Icc
    (neg_le_neg (Nat.cast_le.mpr h')) (Nat.cast_le.mpr h')
  have he : ⋃ n, K n = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨n,hn⟩ := exists_nat_ge |x|
    exact mem_iUnion.mpr ⟨n,abs_le.mp hn⟩
  rw [← he]
  refine le_of_tendsto (tendsto_measure_iUnion_atTop hm) (.of_forall fun n => ?_)
  have hc : IsCompact (K n) := isCompact_Icc
  obtain ⟨f,hf,_,hk,hb⟩ := exists_continuous_one_zero_of_isCompact hc isClosed_empty
    (by simp)
  let g : Trial := ⟨f,hk⟩
  refine (RealRMK.rieszMeasure_le_of_eq_one L (f := g) (fun x => (hb x).1) hc
    (fun x hx => hf hx)).trans (ENNReal.ofReal_le_ofReal (h g ?_))
  exact fun x => (abs_of_nonneg (show 0 ≤ g x from (hb x).1)).le.trans (hb x).2

variable {U : Primitive}

structure VarianceLaw (a : ℝ) (U : Primitive) (x : ℝ) (B : ℝ) (σ : Measure ℝ) : Prop where
  finite : IsFiniteMeasure σ
  mass : σ.real univ ≤ B
  eval : ∀ f : Trial, deriv (U .variance f) x = a * ∫ y, f y ∂σ

theorem Observed.variance (h : Observed a E ω K q p t P ν U) (hx : Common U x) :
    ∃ σ : Measure ℝ, VarianceLaw a U x (maxRate a K/a) σ := by
  let L := h.varTest hx
  have hb : ∀ f : Trial, (∀ y, |f y| ≤ 1) → L f ≤ maxRate a K / a := by
    intro f hf
    have hh := h.rate_bound .variance x hf
    rw [one_mul] at hh
    exact div_le_div_of_nonneg_right ((le_abs_self _).trans hh) h.positive.le
  have hσ := rmk_finite_bound L hb
  refine ⟨_,⟨hσ.trans_lt ENNReal.ofReal_lt_top⟩,?_,?_⟩
  · exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hσ).trans
      (ENNReal.toReal_ofReal (div_pos h.maxRate_pos h.positive).le).le
  · intro f
    rw [RealRMK.integral_rieszMeasure]
    exact (mul_div_cancel₀ _ h.positive.ne').symm

end RegularCapacity.GaussianPath
end

/-!
# No row variance accumulates on a plateau at physical time zero
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open Obstruction LimitClock
universe u
variable {a : ℝ} {E : ℕ → Experiment.{u}}
variable {ω : ∀ i, Sample (E i)} {K : ℝ} {q : ℕ → Probe}
variable {p t : ℝ → ℝ}
open Spectral Endpoint
variable {v : ℕ → ℕ} {x : ℝ}
open Columns
variable {A : ℕ → ℕ → Law}
variable {P : Path}
variable {ν : ℝ → ProbabilityMeasure ℝ}
variable {y B C : ℝ} {b : Channel} {f g : Trial}

theorem small_variance (e : Experiment.{u}) (w : Sample e) {s : ℝ}
    (hs : s ∈ Icc (0:ℝ) 1) (h : ∀ u ∈ Icc (0:ℝ) s, Bound (Y e u w) B)
    (hf : ∀ y, |f y| ≤ C) :
    |flow e w .variance 0 s f| ≤ C * (2*B*(colMass e 0 s w/e.n) + 2*e.aspect*s) := by
  have hv (u : ℝ) (hu : u ∈ Icc (0:ℝ) s) :
      (∑ i, |channel e w .variance i u|) ≤ 2*B*(∑ j, colVol e j u w) + 2*e.m := by
    have he (i) : |channel e w .variance i u| = rowVol e i u w :=
      abs_of_nonneg (vol_nonneg e _ _ _)
    simp only [he]
    linarith only [row_vol_total e w (h u hu)]
  have hh := integrated_cost_of_bound e w .variance (2*B) le_rfl hs.1 hs.2 hv
  rw [sub_zero] at hh
  exact (transport_bound (Z := margin e w) e.n_pos (channel_int e w .variance)
    le_rfl hs.2 (f := ⇑f) (fun _ _ => hf _)).trans
      (mul_le_mul_of_nonneg_left hh ((abs_nonneg _).trans (hf 0)))

variable {U : Primitive}

theorem Observed.stopped (h : Observed a E ω K q p t P ν U)
    (hx : p x = 0) (f : Trial) : U .variance f x = 0 := by
  obtain ⟨C,hC,hf⟩ := trial_bound f
  suffices |U .variance f x| ≤ 0 by exact abs_nonpos_iff.mp this
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let B := ε/(4*C)
  have hb : 0 < B := by unfold B; positivity
  have ht := (tendsto_const_nhds (x := 2*B*2)).add
    ((h.regime.aspect.const_mul 2).mul (h.phys x))
  have he : C*(2*B*2 + 2*a*p x) = ε := by
    rw [hx,mul_zero,add_zero]
    unfold B
    field_simp
    norm_num
  have hl := ht.const_mul C
  rw [he] at hl
  rw [zero_add]
  refine le_of_tendsto_of_tendsto (h.limit .variance f x).abs hl ?_
  filter_upwards [h.design_small hx hb,h.trace_cap] with i hi hm
  have hs := phys_mem (E i) x
  have ht' : colMass (E i) 0 (physical (E i) x) (ω i)/(E i).n ≤ 2 := by
    have hn := mass_pos (E i) (physical (E i) x) 1 (ω i)
    rw [← mass_delta _ hs.1 hs.2 le_rfl] at hn
    exact (div_le_div_of_nonneg_right (sub_nonneg.1 hn) (E i).n_pos.le).trans hm
  refine (small_variance (E i) (ω i) hs hi (f := f) hf).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add_left
    (mul_le_mul_of_nonneg_left ht' (by positivity : 0 ≤ 2*B)) _) hC.le

theorem Observed.stopped_derivative (h : Observed a E ω K q p t P ν U)
    (hx : p x = 0) (f : Trial) : deriv (U .variance f) x = 0 := by
  by_cases hh : DifferentiableAt ℝ (U .variance f) x
  · have hd : HasDerivWithinAt (U .variance f) 0 (Iic x) x :=
      (hasDerivWithinAt_const x _ (0:ℝ)).congr (fun y hy => h.stopped
        (le_antisymm ((h.pair.phys.mono hy).trans_eq hx) (h.pair.phys.mem y).1) f)
        (h.stopped hx f)
    exact (hh.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic x)).symm.trans
      (hd.derivWithin (uniqueDiffWithinAt_Iic x))
  exact deriv_zero_of_not_differentiableAt hh

end RegularCapacity.GaussianPath
end
