import RegularCapacity.GaussianPath.ColumnCurve
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Representing normalized positive functionals on the column interval
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Columns

open MeasureTheory Filter Topology Set
open scoped CompactlySupported
open CompactlySupportedContinuousMap
abbrev Box := Icc (-1:ℝ) 1

/-- All identities are required only on continuous test functions. -/
structure Functional (F : (ℝ → ℝ) → ℝ) : Prop where
  add : ∀ f g, Continuous f → Continuous g → F (fun x => f x+g x) = F f+F g
  scale : ∀ a f, Continuous f → F (fun x => a*f x) = a*F f
  mono : ∀ f g, Continuous f → Continuous g → (∀ x ∈ Box, f x ≤ g x) → F f ≤ F g
  one : F (fun _ => 1) = 1

def intoBox (x : ℝ) : Box := ⟨cut (-1) 1 x,cut_range (by norm_num) x⟩

theorem intoBox_cont : Continuous intoBox := (cut_cont _ _).subtype_mk _

def extendBox (f : C_c(Box, ℝ)) (x : ℝ) := f (intoBox x)

theorem extendBox_cont (f : C_c(Box, ℝ)) : Continuous (extendBox f) :=
  f.continuous.comp intoBox_cont

def restrictBox (f : ℝ → ℝ) (hf : Continuous f) : C_c(Box, ℝ) :=
  continuousMapEquiv ⟨fun x => f x, hf.comp continuous_subtype_val⟩

theorem extend_eq (f : ℝ → ℝ) (hf : Continuous f) (x : ℝ) (hx : x ∈ Box) :
    extendBox (restrictBox f hf) x = f x :=
  congrArg f (cut_eq hx)

namespace Functional
variable {F : (ℝ → ℝ) → ℝ} (h : Functional F)

def positive : C_c(Box, ℝ) →ₚ[ℝ] ℝ where
  toFun f := F (extendBox f)
  map_add' f g := h.add _ _ (extendBox_cont f) (extendBox_cont g)
  map_smul' a f := h.scale a _ (extendBox_cont f)
  monotone' := by
    intro f g he
    exact h.mono _ _ (extendBox_cont _) (extendBox_cont _) fun x _ => he (intoBox x)

theorem represent (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ x : Box, f x ∂RealRMK.rieszMeasure h.positive) = F f := by
  refine (RealRMK.integral_rieszMeasure h.positive (restrictBox f hf)).trans ?_
  change F (extendBox (restrictBox f hf)) = F f
  exact le_antisymm (h.mono _ _ (extendBox_cont _) hf fun x hx => (extend_eq f hf x hx).le)
    (h.mono _ _ hf (extendBox_cont _) fun x hx => (extend_eq f hf x hx).ge)

theorem probability : IsProbabilityMeasure (RealRMK.rieszMeasure h.positive) := by
  have h₁ := (h.represent (fun _ => 1) continuous_const).trans h.one
  rw [integral_const,smul_eq_mul,mul_one] at h₁
  constructor
  have hu : (RealRMK.rieszMeasure h.positive) univ ≠ ⊤ := by
    intro ht
    rw [Measure.real,ht,ENNReal.toReal_top] at h₁
    exact zero_ne_one h₁
  rw [← ENNReal.ofReal_toReal hu,← Measure.real,h₁,ENNReal.ofReal_one]

def law : Law where
  μ := (RealRMK.rieszMeasure h.positive).map Subtype.val
  probability := by
    have := h.probability
    constructor
    rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
      preimage_univ,measure_univ]
  support := (ae_map_iff measurable_subtype_coe.aemeasurable measurableSet_Icc).mpr
    (.of_forall fun x => x.property)

theorem eval (f : ℝ → ℝ) (hf : Continuous f) : h.law.eval f = F f :=
  (integral_map measurable_subtype_coe.aemeasurable hf.measurable.aestronglyMeasurable).trans
    (h.represent f hf)

end Functional

end RegularCapacity.Columns
end

/-!
# Antiderivatives and finite differences of a column law
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Columns

open MeasureTheory Filter Topology Set
variable {r x y : ℝ} {M : ℝ → Law}

def antideriv (f : ℝ → ℝ) (x : ℝ) := ∫ y in (0:ℝ)..x, f y

theorem antideriv_at {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (antideriv f) (f x) x :=
  (hf.integral_hasStrictDerivAt 0 x).hasDerivAt

theorem antideriv_cont {f : ℝ → ℝ} (hf : Continuous f) : Continuous (antideriv f) :=
  continuous_iff_continuousAt.mpr fun x => (antideriv_at hf x).continuousAt

def Test.twice {f : ℝ → ℝ} (hf : Continuous f) : Test where
  f := antideriv (antideriv f)
  d := antideriv f
  dd := f
  first := antideriv_at (antideriv_cont hf)
  second := antideriv_at hf
  continuous := hf

def Test.plus (T U : Test) : Test where
  f x := T.f x+U.f x
  d x := T.d x+U.d x
  dd x := T.dd x+U.dd x
  first x := (T.first x).add (U.first x)
  second x := (T.second x).add (U.second x)
  continuous := T.continuous.add U.continuous

def Test.scale (a : ℝ) (T : Test) : Test where
  f x := a*T.f x
  d x := a*T.d x
  dd x := a*T.dd x
  first x := (T.first x).const_mul a
  second x := (T.second x).const_mul a
  continuous := continuous_const.mul T.continuous

def Test.minus (T U : Test) := T.plus (U.scale (-1))

def inc (M : ℝ → Law) (x y : ℝ) (T : Test) :=
  2*((M y).eval T.f-(M x).eval T.f)/(y-x)

theorem inc_plus (M : ℝ → Law) (x y : ℝ) (T U : Test) :
    inc M x y (T.plus U) = inc M x y T + inc M x y U := by
  simp only [inc,Test.plus,Law.eval,
    fun z => integral_add ((M z).integrable T.cont) ((M z).integrable U.cont)]
  ring

theorem inc_scale (M : ℝ → Law) (x y a : ℝ) (T : Test) :
    inc M x y (T.scale a) = a * inc M x y T := by
  simp only [inc,Test.scale,Law.eval,integral_const_mul]
  ring

theorem inc_sub (M : ℝ → Law) (x y : ℝ) (T U : Test) :
    inc M x y (T.minus U) = inc M x y T - inc M x y U := by
  rw [Test.minus,inc_plus,inc_scale]
  ring

variable (h : Curve r M)
include h

theorem Curve.inc_eq (x y : ℝ) {T U : Test} (he : ∀ z ∈ Box, T.dd z = U.dd z) :
    inc M x y T = inc M x y U := by
  have he' (z) (hz : z ∈ Box) : |(T.minus U).dd z| ≤ 0 := by
    simp [Test.minus,Test.plus,Test.scale,he z hz]
  have hh := h.estimate x y (T.minus U) 0 he'
  rw [zero_mul,abs_nonpos_iff] at hh
  rw [← sub_eq_zero,← inc_sub,inc,hh,zero_div]

theorem Curve.inc_mono (hx : x ∈ Icc r 1) (hy : y ∈ Icc r 1) (hxy : x ≤ y)
    {T U : Test} (he : ∀ z ∈ Box, T.dd z ≤ U.dd z) : inc M x y T ≤ inc M x y U := by
  rw [← sub_nonneg,← inc_sub]
  refine div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr
    (h.mono x hx y hy hxy _ ?_))) (sub_nonneg.mpr hxy)
  intro z hz
  simpa only [Test.minus,Test.plus,Test.scale,neg_one_mul,← sub_eq_add_neg] using
    (sub_nonneg.mpr (he z hz))

theorem Curve.inc_square (hx : x ∈ Icc r 1) (hy : y ∈ Icc r 1) (hxy : x < y) :
    inc M x y (Test.square.scale (1/2)) = 1 := by
  rw [inc_scale,inc]
  change 1/2 * (2*((M y).moment-(M x).moment)/(y-x)) = 1
  rw [h.moment _ hy,h.moment _ hx,mul_div_assoc,div_self (sub_pos.mpr hxy).ne']
  norm_num

end RegularCapacity.Columns
end

/-!
# Probability laws for finite variance-time intervals
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Columns

open MeasureTheory Filter Topology Set
variable {r x y : ℝ} {M : ℝ → Law}

def dividedColumn (M : ℝ → Law) (x y : ℝ) (f : ℝ → ℝ) :=
  2*((M y).eval (antideriv (antideriv f)) - (M x).eval (antideriv (antideriv f)))/(y-x)

variable (h : Curve r M)
include h

theorem Curve.divided_eq (x y : ℝ) (T : Test) :
    dividedColumn M x y T.dd = inc M x y T :=
  h.inc_eq x y (T := Test.twice T.continuous) (U := T) fun _ _ => rfl

theorem Curve.functional (hx : x ∈ Icc r 1) (hy : y ∈ Icc r 1) (hxy : x < y) :
    Functional (dividedColumn M x y) := by
  constructor
  · intro f g hf hg
    exact (h.divided_eq x y ((Test.twice hf).plus (Test.twice hg))).trans
      (inc_plus M x y _ _)
  · intro a f hf
    exact (h.divided_eq x y ((Test.twice hf).scale a)).trans (inc_scale M x y _ _)
  · intro f g hf hg he
    exact h.inc_mono hx hy hxy.le (T := Test.twice hf) (U := Test.twice hg) he
  · have h₁ : (Test.square.scale (1/2)).dd = fun _ => 1 := by
      funext z
      norm_num [Test.scale,Test.square]
    rw [← h₁,h.divided_eq,h.inc_square hx hy hxy]

theorem Curve.chord (hx : x ∈ Icc r 1) (hy : y ∈ Icc r 1) (hxy : x < y) :
    ∃ N : Law, ∀ T : Test, N.eval T.dd = inc M x y T := by
  let hF := h.functional hx hy hxy
  exact ⟨hF.law,fun T => (hF.eval _ T.continuous).trans (h.divided_eq x y T)⟩

def observable (M : ℝ → Law) (T : Test) (x : ℝ) := 2*(M x).eval T.f

theorem Curve.lip (T : Test) : ∃ C, LipschitzWith C (observable M T) := by
  obtain ⟨C,hC,hb⟩ := test_bound T
  refine ⟨C.toNNReal,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [Real.dist_eq,Real.dist_eq,Real.coe_toNNReal _ hC.le,observable,observable,← mul_sub]
  exact h.estimate _ _ T C hb

theorem Curve.derivative (T : Test) :
    ∀ᵐ x, DifferentiableAt ℝ (observable M T) x := by
  obtain ⟨_,hl⟩ := h.lip T
  exact hl.ae_differentiableAt_real

theorem Curve.right_limit (hx : x ∈ Ico r 1) :
    ∃ N : Law, ∀ T : Test, DifferentiableAt ℝ (observable M T) x →
      N.eval T.dd = deriv (observable M T) x := by
  obtain ⟨s,_,hs',hs⟩ := exists_seq_strictAnti_tendsto' hx.2
  choose P hP using fun n => h.chord (x := x) (y := s n)
    ⟨hx.1,hx.2.le⟩ ⟨hx.1.trans (hs' n).1.le,(hs' n).2.le⟩ (hs' n).1
  obtain ⟨N,b,hb,he⟩ := Law.extract P
  refine ⟨N,fun T ht => tendsto_nhds_unique (he _ T.continuous) ?_⟩
  have hv : Tendsto s atTop (𝓝[≠] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨hs,.of_forall fun n => (hs' n).1.ne'⟩
  have hw := ht.hasDerivAt.tendsto_slope.comp (hv.comp hb.tendsto_atTop)
  refine hw.congr fun n => ?_
  dsimp only [Function.comp_apply]
  rw [hP,inc,slope_def_field,observable,observable,← mul_sub]

end RegularCapacity.Columns
end

/-!
# Borel selection of the rate from countably many smooth tests
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Columns

open MeasureTheory Filter Topology Set
variable {r x y : ℝ} {M : ℝ → Law}
open GaussianPath
variable {U : ℕ → Test} {K : ℝ → Law}

def regularSet (r : ℝ) (M : ℝ → Law) (U : ℕ → Test) : Set ℝ :=
  {x | x ∈ Ico r 1 ∧ ∀ j, DifferentiableAt ℝ (observable M (U j)) x}

theorem regular_meas (r : ℝ) (M : ℝ → Law) (U : ℕ → Test) :
    MeasurableSet (regularSet r M U) := by
  have he : regularSet r M U = Ico r 1 ∩ ⋂ j, {x | DifferentiableAt ℝ (observable M (U j)) x} := by
    ext x
    simp only [regularSet,mem_ofPred_eq,mem_inter_iff,mem_iInter]
  rw [he]
  exact measurableSet_Ico.inter (MeasurableSet.iInter fun j =>
    measurableSet_of_differentiableAt ℝ (observable M (U j)))

theorem regular_ae (h : Curve r M) (U : ℕ → Test) :
    ∀ᵐ x ∂volume.restrict (Ioc r 1), x ∈ regularSet r M U := by
  have he : ∀ᵐ x ∂volume.restrict (Ioc r 1), x ≠ 1 := by rw [ae_iff]; simp
  filter_upwards [ae_restrict_mem measurableSet_Ioc,he,ae_restrict_of_ae
    (ae_all_iff.mpr (fun j => h.derivative (U j)))] with x hx he hu
  exact ⟨⟨hx.1.le,hx.2.lt_of_ne he⟩,hu⟩

def Version (r : ℝ) (M K : ℝ → Law) (U : ℕ → Test) : Prop :=
  (∀ x ∈ regularSet r M U, ∀ T : Test, DifferentiableAt ℝ (observable M T) x →
    (K x).eval T.dd = deriv (observable M T) x) ∧
  ∀ x ∉ regularSet r M U, K x = Positive.origin

theorem Curve.version (h : Curve r M) (U : ℕ → Test) :
    ∃ K, Version r M K U := by
  classical
  choose N hn using fun (x : ℝ) (hx : x ∈ regularSet r M U) => h.right_limit hx.1
  refine ⟨fun x => if hx : x ∈ regularSet r M U then N x hx else Positive.origin,?_,?_⟩
  · intro x hx T ht
    simp only [dite_eq_left hx]
    exact hn x hx T ht
  · intro x hx
    simp only [dite_eq_right hx]

theorem Version.meas_test (h : Version r M K U) (j : ℕ) :
    Measurable (fun x => (K x).eval (U j).dd) := by
  classical
  have he : (fun x => (K x).eval (U j).dd) = fun x =>
      if x ∈ regularSet r M U then deriv (observable M (U j)) x
      else Positive.origin.eval (U j).dd := by
    funext x
    by_cases hx : x ∈ regularSet r M U
    · rw [ite_eq_left hx]
      exact h.1 x hx _ (hx.2 j)
    · rw [ite_eq_right hx,h.2 x hx]
  rw [he]
  exact Measurable.ite (regular_meas r M U)
    (measurable_deriv (observable M (U j))) measurable_const

theorem Law.near (A : Law) {f g : ℝ → ℝ} {ε : ℝ} (hf : Continuous f) (hg : Continuous g)
    (hh : ∀ x ∈ Box, |f x-g x| ≤ ε) : dist (A.eval f) (A.eval g) ≤ ε := by
  rw [dist_eq_norm,Law.eval,Law.eval,← integral_sub (A.integrable hf) (A.integrable hg)]
  have hb : ∀ᵐ x ∂A.μ, ‖f x-g x‖ ≤ ε := A.support.mono fun x hx =>
    (Real.norm_eq_abs _).trans_le (hh x hx)
  simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const hb

theorem Version.measurable (h : Version r M K U) (hu : ColDense U) (f : ℝ → ℝ) (hf : Continuous f) :
    Measurable (fun x => (K x).eval f) := by
  choose b _ hb using fun n => hu (Test.twice hf) _ (Spectral.accuracy_pos n)
  apply measurable_of_tendsto_metrizable (fun n => h.meas_test (b n))
  rw [tendsto_pi_nhds]
  intro x
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) Spectral.accuracy_zero
  rw [dist_comm]
  exact Law.near _ hf (U (b n)).continuous (hb n)

end RegularCapacity.Columns
end

/-!
# Recovering the suffix equation in column time
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Columns

open MeasureTheory Filter Topology Set
variable {r x y : ℝ} {M : ℝ → Law}
open GaussianPath
variable {U : ℕ → Test} {K : ℝ → Law}

theorem Version.derivative (h : Version r M K U) (hc : Curve r M) (T : Test) :
    ∀ᵐ x ∂volume.restrict (Ioc r 1), (K x).eval T.dd = deriv (observable M T) x := by
  filter_upwards [regular_ae hc U,ae_restrict_of_ae (hc.derivative T)] with x hx hh
  exact h.1 x hx T hh

theorem Version.evolves (h : Version r M K U) (hc : Curve r M) (T : Test)
    {y : ℝ} (hy : y ∈ Icc r 1) :
    (M y).eval T.f - (M r).eval T.f = 1/2 * ∫ s in Ioc r y, (K s).eval T.dd := by
  obtain ⟨C,hl⟩ := hc.lip T
  have hh : (∫ s in Ioc r y, (K s).eval T.dd) =
      observable M T y - observable M T r := by
    have he : (fun s => (K s).eval T.dd) =ᵐ[volume.restrict (Ioc r y)]
        deriv (observable M T) :=
      (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc le_rfl hy.2) le_rfl)) (h.derivative hc T)
    rw [integral_congr_ae he,← intervalIntegral.integral_of_le hy.1]
    exact hl.lipschitzOnWith.absolutelyContinuousOnInterval.integral_deriv_eq_sub
  rw [hh,observable,observable]
  ring

theorem Curve.path (hc : Curve r M) : ∃ P : Path, P.state = M ∧ Evolves P 1 r 1 ∧
    ∀ T : Test, ∀ᵐ x ∂volume.restrict (Ioc r 1),
      (P.rate x).eval T.dd = deriv (observable M T) x := by
  obtain ⟨U,hU⟩ := dense_cols
  obtain ⟨K,hK⟩ := hc.version U
  exact ⟨⟨M,K,hc.cont,hK.measurable hU⟩,rfl,fun T _ hy => hK.evolves hc T hy,hK.derivative hc⟩

end RegularCapacity.Columns
end
